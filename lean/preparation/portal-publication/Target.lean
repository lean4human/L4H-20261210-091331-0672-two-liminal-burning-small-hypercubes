import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Lattice.Nat

open Finset
open scoped symmDiff

abbrev CubeLiminalBurning.Vertex (n : ℕ) := Finset (Fin n)

/-- Fire persists and spreads simultaneously across one edge from each burned vertex. -/
def CubeLiminalBurning.spread {n : ℕ} (burned : Finset (CubeLiminalBurning.Vertex n)) :
    Finset (CubeLiminalBurning.Vertex n) :=
  burned ∪ burned.biUnion (fun a => (univ : Finset (Fin n)).image fun i => a ∆ {i})

open CubeLiminalBurning

/-- The vertices available for a fresh reveal after propagation. -/
def CubeLiminalBurning.fresh {n : ℕ} (burned revealed : Finset (Vertex n)) :
    Finset (Vertex n) :=
  univ \ (spread burned ∪ revealed)

/-- Reveal exactly the capacity, or all fresh vertices if fewer remain. -/
def CubeLiminalBurning.legalMenu {n : ℕ} (k : ℕ)
    (burned revealed menu : Finset (Vertex n)) : Prop :=
  menu ⊆ fresh burned revealed ∧ menu.card = min k (fresh burned revealed).card

/-- An unburned vertex is eligible if it has been revealed in any round so far. -/
def CubeLiminalBurning.eligible {n : ℕ} (burned revealed menu : Finset (Vertex n)) :
    Finset (Vertex n) :=
  (revealed ∪ menu) \ spread burned

/-- The Arsonist can finish within the specified number of rounds. -/
def CubeLiminalBurning.wins {n : ℕ} (k : ℕ) : ℕ → Finset (Vertex n) → Finset (Vertex n) → Prop
  | 0, burned, _ => burned = univ
  | rounds + 1, burned, revealed =>
      spread burned = univ ∨
        ∀ menu, legalMenu k burned revealed menu →
          ∃ a ∈ eligible burned revealed menu,
            CubeLiminalBurning.wins k rounds (insert a (spread burned)) (revealed ∪ menu)

/-- Both the burned and revealed sets are empty initially. -/
noncomputable def CubeLiminalBurning.burningTime (k n : ℕ) : ℕ :=
  sInf {rounds : ℕ | wins k rounds (∅ : Finset (Vertex n)) ∅}

/-- The exact two-liminal burning number with persistent ignition eligibility. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 6 → CubeLiminalBurning.burningTime 2 n = n
