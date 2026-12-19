import Aleph.«0.4.1.12.2.CycleQuotient»

/-!
# RelayGauge: relay dominance bound and origin-gauge invariance of cycle sums

Consolidation pass for `experiments/012_gr_sr_gm_bell_aleph_one` (Two Ships), paper
Sections I.4 (T-P-04) and I.5, with the Stage 6 correction `S6-04`.

Two mechanisms the Two Ships paper uses are stated here for the first time as general
canonical theorems (previously they existed only as numeric witnesses in the
experiment-local module `Paper012Claims`, e.g. `cycleSum3_gauge_invariant` and
`exp04_relay_bound_witness`):

1. **Origin-gauge invariance of closed cycle sums (I.5 / S6-04).** For a directed
   comparison table `W` and an arbitrary origin potential `h`, the gauge transform
   `W(i,j) ↦ W(i,j) + h(j) - h(i)` changes the sum of weights around any walk by the
   telescope `h(c n) - h(c 0)`, hence leaves the sum around every *closed* walk
   (`c n = c 0`) exactly invariant. This generalizes the three- and four-cycle
   integer witnesses of the experiment and is the discrete form of the paper's
   `Ω(γ)` origin invariance and of the `m - n + c` cycle-space statement.

2. **Relay dominance bound (T-P-04).** On a triangle with reciprocal decomposition
   `d(i,j) = S(i,j) + W(i,j)`, `S` symmetric and `W` antisymmetric (doubled here to
   stay in `Int`), if all six directed relay excesses
   `2·E(a,b,c) = 2·(d(a,b) + d(b,c) - d(a,c))` are nonnegative, then the antisymmetric
   cycle residual `Ω₂ = 2W(i,j) + 2W(j,k) - 2W(i,k)` satisfies

   `|Ω₂| ≤ min{ D₁, D₂, D₃ }`,

   `D₁ = 2S(i,j) + 2S(j,k) - 2S(i,k)`, `D₂ = 2S(i,j) + 2S(i,k) - 2S(j,k)`,
   `D₃ = 2S(j,k) + 2S(i,k) - 2S(i,j)`, and each `Dₒ` is itself nonnegative. This is
   the paper's `|Ω_ijk| ≤ min{S_ij+S_jk−S_ik, S_ij+S_ik−S_jk, S_jk+S_ik−S_ij}` in
   doubled integer units.

The origin shift `d(i,j) ↦ d(i,j) + u(j) - u(i)` (the corrected normalized form of
`S6-04`) leaves `2S` and `2E` invariant and moves `2W` by `2(u(j) - u(i))`; the closed
cycle sum is invariant, matching the experiment receipts
`op06_origin_gauge_preserves_r_s_and_cycle_holonomy` and `cycleSum3/4_gauge_invariant`.

Correspondence classification (consolidation crosswalk): the experiment witnesses are
SPECIALIZATION of `walkSum_gauge_closed` and `relay_dominance_bound`; no earlier Aleph
module states either result (surveyed: `Aleph.CyclePeriod`, `Aleph.AnchoredCycle`,
`Aleph.CycleQuotient`, `Aleph.RelativeClocks`).

AuthorityEffect: None.

Terms: walks are `Nat → V` with an explicit closing hypothesis `c n = c 0`; the
triangle index set is `Fin 3`; all weights are `Int`.
-/