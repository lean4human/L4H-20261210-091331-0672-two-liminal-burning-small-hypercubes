import Target

/-!
Two-liminal burning on the hypercubes of dimensions two through six.

The argument and the Saboteur strategy table are adapted from TrureTuring,
`D5/S3/Combinatorics/Graph/Hypercube/LiminalBurning.lean` at revision
1161e97e2525bf5f234321685d4420c8c52f30a4 (Apache-2.0). Here the state is passed
as the separate burned and revealed sets of the frozen target.

Upper bound: after the first ignition at a vertex `a`, the closed Hamming ball of
radius `r` around `a` is burned after `r` further propagations, so the whole cube
except possibly the antipode of `a` burns after `n - 1` propagations, and the final
ignition handles the antipode.

Lower bound: an explicit adaptive Saboteur strategy offers two fresh vertices in
each of the first `n - 1` rounds and leaves one vertex unburned at the deadline.
The kernel checks the finite strategy table for each dimension.
-/

open Finset
open scoped symmDiff
open CubeLiminalBurning

/-- Hamming distance in the subset model of the cube. -/
def LBP.distance {n : ℕ} (a b : Vertex n) : ℕ := (a ∆ b).card

/-- Cube adjacency: the two subsets differ in exactly one coordinate. -/
def LBP.Adjacent {n : ℕ} (a b : Vertex n) : Prop := LBP.distance a b = 1

theorem LBP.adjacent_iff_flip {n : ℕ} (a b : Vertex n) :
    LBP.Adjacent a b ↔ ∃ i : Fin n, b = a ∆ {i} := by
  change (a ∆ b).card = 1 ↔ _
  constructor
  · intro h
    obtain ⟨i, hi⟩ := card_eq_one.mp h
    exact ⟨i, by rw [← hi, symmDiff_symmDiff_cancel_left]⟩
  · rintro ⟨i, rfl⟩
    rw [symmDiff_symmDiff_cancel_left, card_singleton]

theorem LBP.mem_spread {n : ℕ} (s : Finset (Vertex n)) (b : Vertex n) :
    b ∈ spread s ↔ b ∈ s ∨ ∃ a ∈ s, LBP.Adjacent a b := by
  simp only [spread, mem_union, mem_biUnion, mem_image, mem_univ, true_and,
    LBP.adjacent_iff_flip]
  exact or_congr_right (exists_congr fun _ => and_congr_right fun _ =>
    exists_congr fun _ => eq_comm)

theorem LBP.distance_triangle {n : ℕ} (a b c : Vertex n) :
    LBP.distance a c ≤ LBP.distance a b + LBP.distance b c :=
  (card_le_card (symmDiff_triangle (a := a) (b := b) (c := c))).trans (card_union_le _ _)

theorem LBP.distance_flip_toward {n : ℕ} {a b : Vertex n} {i : Fin n}
    (hi : i ∈ a ∆ b) : LBP.distance a (b ∆ {i}) + 1 = LBP.distance a b := by
  rw [LBP.distance, ← symmDiff_assoc]
  have hs : ({i} : Vertex n) ⊆ a ∆ b := singleton_subset_iff.mpr hi
  change ((a ∆ b) ∆ ({i} : Vertex n)).card + 1 = (a ∆ b).card
  rw [symmDiff_of_ge hs, sdiff_singleton_eq_erase]
  exact card_erase_add_one hi

/-- One propagation step enlarges a Hamming ball by one. -/
theorem LBP.distance_succ_iff {n : ℕ} (a b : Vertex n) (r : ℕ) :
    LBP.distance a b ≤ r + 1 ↔
      LBP.distance a b ≤ r ∨ ∃ c, LBP.distance a c ≤ r ∧ LBP.Adjacent c b := by
  constructor
  · intro hab
    by_cases h : LBP.distance a b ≤ r
    · exact Or.inl h
    · have hpos : 0 < (a ∆ b).card := by
        change ¬ (a ∆ b).card ≤ r at h
        omega
      obtain ⟨i, hi⟩ := card_pos.mp hpos
      refine Or.inr ⟨b ∆ {i}, ?_, (LBP.adjacent_iff_flip _ _).mpr ⟨i, ?_⟩⟩
      · have := LBP.distance_flip_toward hi
        omega
      · rw [symmDiff_symmDiff_cancel_right]
  · rintro (h | ⟨c, hac, hcb⟩)
    · omega
    · exact (LBP.distance_triangle a c b).trans (by unfold LBP.Adjacent at hcb; omega)

/-- On an unfinished board every legal menu leaves an eligible vertex. -/
theorem LBP.eligible_nonempty {n k : ℕ} {burned revealed menu : Finset (Vertex n)}
    (hk : 0 < k) (hm : legalMenu k burned revealed menu) (h : spread burned ≠ univ) :
    (eligible burned revealed menu).Nonempty := by
  obtain ⟨v, _, hv⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, h⟩)
  by_cases hr : v ∈ revealed
  · exact ⟨v, mem_sdiff.mpr ⟨mem_union_left _ hr, hv⟩⟩
  · have hf : v ∈ fresh burned revealed := by simp [fresh, hv, hr]
    have hc : 0 < (fresh burned revealed).card := card_pos.mpr ⟨v, hf⟩
    have hmc : 0 < menu.card := by rw [hm.2]; omega
    obtain ⟨a, ha⟩ := card_pos.mp hmc
    exact ⟨a, mem_sdiff.mpr ⟨mem_union_right _ ha,
      fun h => (mem_sdiff.mp (hm.1 ha)).2 (mem_union_left _ h)⟩⟩

theorem LBP.antipode_of_not_near {n : ℕ} (hn : 1 ≤ n) {a b : Vertex n}
    (h : ¬ LBP.distance a b ≤ n - 1) : b = a ∆ univ := by
  have hc : (a ∆ b).card ≤ n := by simpa using card_le_univ (a ∆ b)
  change ¬ (a ∆ b).card ≤ n - 1 at h
  have he : a ∆ b = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using
    (show n ≤ (a ∆ b).card by omega))
  rw [← he, symmDiff_symmDiff_cancel_left]

/-- If the radius-`r` ball around a source is burned and `r + t = n - 1`,
the Arsonist finishes within the next `t` rounds. -/
theorem LBP.wins_with_ball {n k : ℕ} (hk : 0 < k) (hn : 1 ≤ n) (t : ℕ) (ht : 1 ≤ t)
    (burned revealed : Finset (Vertex n)) (a : Vertex n) (r : ℕ)
    (horizon : r + t = n - 1)
    (hball : ∀ x, LBP.distance a x ≤ r → x ∈ burned) : wins k t burned revealed := by
  induction t generalizing burned revealed r with
  | zero => omega
  | succ t ih =>
    change spread burned = univ ∨ _
    by_cases hfull : spread burned = univ
    · exact Or.inl hfull
    · refine Or.inr fun menu hm => ?_
      have hball' : ∀ x, LBP.distance a x ≤ r + 1 → x ∈ spread burned := by
        intro x hx
        rcases (LBP.distance_succ_iff a x r).mp hx with h | ⟨c, hc, hcx⟩
        · exact (LBP.mem_spread _ _).mpr (Or.inl (hball x h))
        · exact (LBP.mem_spread _ _).mpr (Or.inr ⟨c, hball c hc, hcx⟩)
      obtain ⟨b, hb⟩ := LBP.eligible_nonempty hk hm hfull
      refine ⟨b, hb, ?_⟩
      cases t with
      | zero =>
        change insert b (spread burned) = univ
        apply eq_univ_of_forall
        intro x
        by_cases hx : x ∈ spread burned
        · exact mem_insert_of_mem hx
        · have hb' := (mem_sdiff.mp hb).2
          have hr : r + 1 = n - 1 := by omega
          have ha₁ := LBP.antipode_of_not_near hn (a := a)
            (fun h => hx (hball' x (hr.symm ▸ h)))
          have ha₂ := LBP.antipode_of_not_near hn (a := a)
            (fun h => hb' (hball' b (hr.symm ▸ h)))
          rw [ha₁.trans ha₂.symm]
          exact mem_insert_self _ _
      | succ t =>
        exact ih (by omega) (insert b (spread burned)) (revealed ∪ menu) (r + 1) (by omega)
          (fun x hx => mem_insert_of_mem (hball' x hx))

/-- Upper bound: the Arsonist wins within `n` rounds on the `n`-cube. -/
theorem LBP.wins_dimension {k n : ℕ} (hk : 0 < k) (hn : 2 ≤ n) :
    wins k n (∅ : Finset (Vertex n)) ∅ := by
  have hs : spread (∅ : Finset (Vertex n)) = ∅ := by simp [spread]
  have hfull : spread (∅ : Finset (Vertex n)) ≠ univ := by
    rw [hs]
    exact fun h => Finset.notMem_empty (∅ : Vertex n) (h.symm ▸ mem_univ _)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  refine Or.inr fun menu hm => ?_
  obtain ⟨a, ha⟩ := LBP.eligible_nonempty hk hm hfull
  refine ⟨a, ha, LBP.wins_with_ball hk (by omega) t (by omega) _ _ a 0 (by omega) ?_⟩
  intro x hx
  have he : a = x := Finset.symmDiff_eq_empty.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero hx))
  subst x
  exact mem_insert_self _ _

/-- A finite adaptive Saboteur strategy branches on which offered vertex is ignited.
A leaf names one vertex still unburned at the deadline. -/
inductive LBP.SaboteurTree (n : ℕ) where
  | leaf (survivor : Vertex n)
  | offer (left right : Vertex n) (ifLeft ifRight : LBP.SaboteurTree n)

/-- Table coordinates are numbered from one. -/
def LBP.coords (n : ℕ) (xs : List ℕ) : Vertex n :=
  univ.filter fun i => i.val + 1 ∈ xs

def LBP.swapCoords {n : ℕ} (i j : ℕ) (a : Vertex n) : Vertex n :=
  univ.filter fun c =>
    if c.val + 1 = i then (LBP.coords n [j] ∩ a).Nonempty
    else if c.val + 1 = j then (LBP.coords n [i] ∩ a).Nonempty
    else c ∈ a

/-- Menus in normalized subset coordinates. The frame maps the current
normalized coordinates back to the original board. -/
def LBP.tableStrategy (n : ℕ) : LBP.SaboteurTree n :=
  let vertex := LBP.coords n
  let terminal := fun (frame : Vertex n → Vertex n) =>
    let a := frame (vertex ((List.range (n - 1)).map (· + 2)))
    let b := frame univ
    LBP.SaboteurTree.offer a b (.leaf b) (.leaf a)
  let roundFour := fun (frame : Vertex n → Vertex n) =>
    if n ≤ 5 then terminal frame
    else
      .offer (frame (vertex [1, 4, 5, 6])) (frame (vertex [1, 3, 5, 6]))
        (terminal frame) (terminal frame)
  let roundThree := fun (frame : Vertex n → Vertex n) =>
    if n ≤ 4 then terminal frame
    else
      .offer (frame (vertex [1, 3, 4])) (frame (vertex [1, 3, 5]))
        (roundFour frame) (roundFour (frame ∘ LBP.swapCoords 4 5))
  let roundTwo := fun (frame : Vertex n → Vertex n) =>
    if n ≤ 3 then terminal frame
    else
      .offer (frame (vertex [1, 2])) (frame (vertex [1, 3]))
        (roundThree frame) (roundThree (frame ∘ LBP.swapCoords 2 3))
  let one := vertex [1]
  if n = 2 then .offer ∅ one (.leaf one) (.leaf ∅)
  else .offer ∅ one (roundTwo id) (roundTwo (fun a => a ∆ one))

/-- Sources are listed newest first. The newest fire has radius `r`, and each
earlier fire has radius one larger than the fire after it. -/
def LBP.near {n : ℕ} (v : Vertex n) : List (Vertex n) → ℕ → Bool
  | [], _ => false
  | a :: sources, r => decide (LBP.distance a v ≤ r) || LBP.near v sources (r + 1)

theorem LBP.near_cons {n : ℕ} (v a : Vertex n) (sources : List (Vertex n)) (r : ℕ) :
    LBP.near v (a :: sources) r = true ↔
      LBP.distance a v ≤ r ∨ LBP.near v sources (r + 1) = true := by
  simp [LBP.near]

theorem LBP.near_succ {n : ℕ} (v : Vertex n) (sources : List (Vertex n)) (r : ℕ) :
    LBP.near v sources (r + 1) = true ↔
      LBP.near v sources r = true ∨ ∃ c, LBP.near c sources r = true ∧ LBP.Adjacent c v := by
  induction sources generalizing r with
  | nil => simp [LBP.near]
  | cons a sources ih =>
    rw [LBP.near_cons, LBP.distance_succ_iff, ih]
    simp only [LBP.near_cons]
    constructor
    · rintro ((h | ⟨c, hc, hv⟩) | h | ⟨c, hc, hv⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨c, Or.inl hc, hv⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨c, Or.inr hc, hv⟩
    · rintro ((h | h) | ⟨c, (hc | hc), hv⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr ⟨c, hc, hv⟩)
      · exact Or.inr (Or.inr ⟨c, hc, hv⟩)

theorem LBP.near_zero_cons {n : ℕ} (v a : Vertex n) (sources : List (Vertex n)) :
    LBP.near v (a :: sources) 0 = true ↔ v = a ∨ LBP.near v sources 1 = true := by
  rw [LBP.near_cons, Nat.le_zero]
  rw [LBP.distance, card_eq_zero, Finset.symmDiff_eq_empty, eq_comm]

theorem LBP.matches_spread {n : ℕ} {burned : Finset (Vertex n)} {sources : List (Vertex n)}
    (h : ∀ v, v ∈ burned ↔ LBP.near v sources 0 = true) (v : Vertex n) :
    v ∈ spread burned ↔ LBP.near v sources 1 = true := by
  rw [LBP.mem_spread, LBP.near_succ]
  simp only [h]

/-- Check the prescribed menus and the surviving vertices using source distances. -/
def LBP.SaboteurTree.check {n : ℕ} (tree : LBP.SaboteurTree n) (remaining : ℕ)
    (sources revealed : List (Vertex n)) : Bool :=
  match tree, remaining with
  | .leaf v, 0 => !LBP.near v sources 0
  | .offer a b left right, t + 1 =>
      decide (a ≠ b) && !decide (a ∈ revealed) && !decide (b ∈ revealed) &&
        !LBP.near a sources 1 && !LBP.near b sources 1 &&
        (revealed.all fun v => LBP.near v sources 1) &&
        left.check t (a :: sources) (a :: b :: revealed) &&
        right.check t (b :: sources) (a :: b :: revealed)
  | _, _ => false

/-- A checked strategy tree prevents the Arsonist from winning in the given horizon. -/
theorem LBP.SaboteurTree.refutes_wins {n : ℕ} (tree : LBP.SaboteurTree n)
    {t : ℕ} {burned revealedSet : Finset (Vertex n)} {sources revealed : List (Vertex n)}
    (hburned : ∀ v, v ∈ burned ↔ LBP.near v sources 0 = true)
    (hrevealed : ∀ v, v ∈ revealedSet ↔ v ∈ revealed)
    (hcheck : tree.check t sources revealed = true) : ¬ wins 2 t burned revealedSet := by
  induction tree generalizing t burned revealedSet sources revealed with
  | leaf v =>
    cases t with
    | zero =>
      intro hw
      have hc : LBP.near v sources 0 = false := by
        simpa [LBP.SaboteurTree.check] using hcheck
      exact Bool.noConfusion (hc.symm.trans ((hburned v).mp (hw ▸ mem_univ v)))
    | succ t => simp [LBP.SaboteurTree.check] at hcheck
  | offer a b left right ihl ihr =>
    cases t with
    | zero => simp [LBP.SaboteurTree.check] at hcheck
    | succ t =>
      simp only [LBP.SaboteurTree.check, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true] at hcheck
      rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨hne, hra⟩, hrb⟩, hba⟩, hbb⟩, hold⟩, hl⟩, hr⟩
      let menu : Finset (Vertex n) := {a, b}
      have hunburned : ∀ v ∈ menu, v ∉ spread burned := by
        intro v hv hb
        have hc := (LBP.matches_spread hburned v).mp hb
        simp only [menu, mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Bool.noConfusion (hba.symm.trans hc)
        · exact Bool.noConfusion (hbb.symm.trans hc)
      have hfresh : menu ⊆ fresh burned revealedSet := by
        intro v hv
        refine mem_sdiff.mpr ⟨mem_univ v, ?_⟩
        rintro hb
        rcases mem_union.mp hb with hb | hv'
        · exact hunburned v hv hb
        · have hv' := (hrevealed v).mp hv'
          simp only [menu, mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact hra hv'
          · exact hrb hv'
      have hcard : menu.card = 2 := by simp [menu, hne]
      have hlegal : legalMenu 2 burned revealedSet menu :=
        ⟨hfresh, hcard.trans (min_eq_left (hcard ▸ card_le_card hfresh)).symm⟩
      have hburned' (v : Vertex n) :
          ∀ x, x ∈ insert v (spread burned) ↔ LBP.near x (v :: sources) 0 = true := by
        intro x
        rw [mem_insert, LBP.matches_spread hburned, LBP.near_zero_cons]
      have hrevealed' :
          ∀ x, x ∈ revealedSet ∪ menu ↔ x ∈ a :: b :: revealed := by
        intro x
        simp [hrevealed, menu]
      intro hw
      rcases hw with hf | hreply
      · exact hunburned a (by simp [menu]) (hf ▸ mem_univ a)
      · obtain ⟨v, hv, hw⟩ := hreply menu hlegal
        obtain ⟨hv, hb⟩ := mem_sdiff.mp hv
        have hvMenu := (mem_union.mp hv).resolve_left fun hm =>
          hb ((LBP.matches_spread hburned v).mpr (hold v ((hrevealed v).mp hm)))
        simp only [menu, mem_insert, mem_singleton] at hvMenu
        rcases hvMenu with rfl | rfl
        · exact ihl (hburned' _) hrevealed' hl hw
        · exact ihr (hburned' _) hrevealed' hr hw

theorem LBP.table_valid (n : ℕ) (hn : 2 ≤ n) (h6 : n ≤ 6) :
    (LBP.tableStrategy n).check (n - 1) [] [] = true := by
  have h : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Lower bound: the Saboteur prevents a win within `n - 1` rounds. -/
theorem LBP.lower_bound (n : ℕ) (hn : 2 ≤ n) (h6 : n ≤ 6) :
    ¬ wins 2 (n - 1) (∅ : Finset (Vertex n)) ∅ :=
  (LBP.tableStrategy n).refutes_wins (sources := []) (revealed := [])
    (by simp [LBP.near]) (by simp) (LBP.table_valid n hn h6)

theorem LBP.wins_succ {k n t : ℕ} {burned revealed : Finset (Vertex n)}
    (h : wins k t burned revealed) : wins k (t + 1) burned revealed := by
  induction t generalizing burned revealed with
  | zero =>
    left
    apply eq_univ_of_forall
    intro v
    exact (LBP.mem_spread _ _).mpr (Or.inl (h ▸ mem_univ v))
  | succ t ih =>
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr fun menu hm =>
        let ⟨v, hv, hw⟩ := h menu hm
        ⟨v, hv, ih hw⟩

theorem LBP.wins_mono {k n t u : ℕ} {burned revealed : Finset (Vertex n)} (hle : t ≤ u)
    (hw : wins k t burned revealed) : wins k u burned revealed := by
  induction hle with
  | refl => exact hw
  | step _ ih => exact LBP.wins_succ ih

theorem LBP.burning_time_eq_of_bounds {k n t : ℕ}
    (hwin : wins k (t + 1) (∅ : Finset (Vertex n)) ∅)
    (hlose : ¬ wins k t (∅ : Finset (Vertex n)) ∅) :
    burningTime k n = t + 1 := by
  have hmem : burningTime k n ∈ {u | wins k u (∅ : Finset (Vertex n)) ∅} :=
    Nat.sInf_mem ⟨t + 1, hwin⟩
  refine le_antisymm (Nat.sInf_le hwin) ?_
  by_contra! hlt
  exact hlose (LBP.wins_mono (by omega) hmem)

theorem wishpool_solution : wishpool_target_prop := by
  intro n h₂ h₆
  have hn : (n - 1) + 1 = n := by omega
  have hwin := LBP.wins_dimension (k := 2) (by decide) h₂
  simpa only [hn] using LBP.burning_time_eq_of_bounds (hn.symm ▸ hwin) (LBP.lower_bound n h₂ h₆)
