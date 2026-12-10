# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Two-liminal burning of hypercubes in dimensions 2–6 with persistent ignition eligibility

## Original statement

    In the 2-liminal burning game on the hypercube $Q_n$ with persistent ignition eligibility, write $b_2^{\mathrm{pers}}(Q_n)$ for the least number of rounds in which the Arsonist can guarantee that every vertex burns against every legal play by the Saboteur. Prove that $b_2^{\mathrm{pers}}(Q_n)=n$ for every integer $n$ with $2\le n\le 6$.

## Source or original work

    Anthony Bonato, Trent G. Marbach, John Marcoux, and Teddy Mishura, Between Burning and Cooling: Liminal Burning on Graphs, arXiv:2505.10727v1, 15 May 2025. §6, p. 26, opening paragraph on determining and bounding the liminal burning numbers of hypercubes. This entry takes the case k = 2 in dimensions 2–6 under persistent ignition eligibility. Theorem 5 on p. 6 treats dimensions n ≥ 7.

## Definitions and assumptions

    The vertices of $Q_n$ are the subsets of $[n]=\{1,\ldots,n\}$. Two vertices $A$ and $B$ are adjacent exactly when $|A\triangle B|=1$. Initially every vertex is unburned and unrevealed.
    
    At the start of each round fire spreads simultaneously from vertices already burned to all their neighbors. If every vertex has burned after this spread, play stops and the round counts. Otherwise the Saboteur reveals exactly two unburned, previously unrevealed vertices, or all such vertices if fewer than two remain. The Arsonist then ignites one unburned vertex from all vertices revealed so far, including the current reveal. Burned vertices stay burned, and revealed vertices stay revealed. Play stops as soon as all vertices have burned.
