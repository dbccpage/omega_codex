import Aleph.«0.4.1.12.2.CycleQuotient»

/-!
# RelayGauge: relay dominance bound and origin-gauge invariance of cycle sums

Consolidation pass for `atlas/papers/006_quantum_mechanics_and_gravity/000_general_relativity/docs/two_ships` (Two Ships), paper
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

set_option autoImplicit false

namespace Aleph.RelayGauge

/-! ## 1. Walk sums and the origin gauge (paper I.5) -/

/-- Sum of directed edge weights `W(c k, c (k+1))` along the `n`-step walk `c`. -/
def walkSum {V : Type} (W : V → V → Int) (c : Nat → V) : Nat → Int
  | 0 => 0
  | n + 1 => walkSum W c n + W (c n) (c (n + 1))

/-- Origin-gauge transform of a comparison table by a potential `h`
    (paper I.5: `W_ij ↦ W_ij + h_j − h_i`; `S6-04` normalized form). -/
def originGauge {V : Type} (W : V → V → Int) (h : V → Int) : V → V → Int :=
  fun i j => W i j + h j - h i

/-- The gauge contributes exactly the telescope `h(c n) − h(c 0)` to a walk sum. -/
theorem walkSum_gauge_telescope {V : Type} (W : V → V → Int) (h : V → Int)
    (c : Nat → V) (n : Nat) :
    walkSum (originGauge W h) c n = walkSum W c n + (h (c n) - h (c 0)) := by
  induction n with
  | zero => simp [walkSum]
  | succ n ih =>
    simp only [walkSum] at *
    rw [ih]
    simp only [originGauge]
    omega

/-- **Origin invariance of cycle sums (I.5).** Around a closed walk the gauge
    contribution telescopes to zero: `Ω(γ)` is invariant. -/
theorem walkSum_gauge_closed {V : Type} (W : V → V → Int) (h : V → Int)
    (c : Nat → V) (n : Nat) (hcl : c n = c 0) :
    walkSum (originGauge W h) c n = walkSum W c n := by
  rw [walkSum_gauge_telescope, hcl]
  omega

/-! ## 2. Reciprocal triangle decomposition and relay excess (paper I.4, I.5) -/

/-- Doubled symmetric part: `2S(i,j) = d(i,j) + d(j,i)`. -/
def twoS (d : Fin 3 → Fin 3 → Int) (i j : Fin 3) : Int :=
  d i j + d j i

/-- Doubled antisymmetric part: `2W(i,j) = d(i,j) − d(j,i)`. -/
def twoW (d : Fin 3 → Fin 3 → Int) (i j : Fin 3) : Int :=
  d i j - d j i

/-- Doubled relay excess: `2E(i,j,k) = 2·(d(i,j) + d(j,k) − d(i,k))`. -/
def twoE (d : Fin 3 → Fin 3 → Int) (i j k : Fin 3) : Int :=
  2 * (d i j + d j k - d i k)

/-- Doubled antisymmetric relay residual `Ω₂(i,j,k) = 2W(i,j) + 2W(j,k) − 2W(i,k)`. -/
def twoOmega (d : Fin 3 → Fin 3 → Int) (i j k : Fin 3) : Int :=
  twoW d i j + twoW d j k - twoW d i k

/-- Doubled symmetric relay excess `Δ₂S(i,j,k) = 2S(i,j) + 2S(j,k) − 2S(i,k)`. -/
def twoDeltaS (d : Fin 3 → Fin 3 → Int) (i j k : Fin 3) : Int :=
  twoS d i j + twoS d j k - twoS d i k

/-- Relay excess splits exactly into symmetric and antisymmetric parts
    (paper I.4: `E_ijk = Δ^S_ijk + Ω_ijk`). -/
theorem twoE_eq_twoDeltaS_add_twoOmega (d : Fin 3 → Fin 3 → Int) (i j k : Fin 3) :
    twoE d i j k = twoDeltaS d i j k + twoOmega d i j k := by
  simp only [twoE, twoDeltaS, twoOmega, twoS, twoW]
  omega

/-- The reverse relay has the same symmetric part and the opposite antisymmetric part. -/
theorem twoE_reverse_eq_twoDeltaS_sub_twoOmega (d : Fin 3 → Fin 3 → Int) (i j k : Fin 3) :
    twoE d k j i = twoDeltaS d i j k - twoOmega d i j k := by
  simp only [twoE, twoDeltaS, twoOmega, twoS, twoW]
  omega

/-! ## 3. Relay dominance bound (T-P-04) -/

/-- **Relay dominance bound (T-P-04, doubled units).** If the relay through `j`
    dominates the direct comparison in both directions for each of the three chords,
    then every doubled symmetric excess `Dₒ` is nonnegative and bounds the doubled
    antisymmetric residual `Ω₂` from both sides:

    `|Ω₂| ≤ D₁ = twoDeltaS d i j k`,
    `|Ω₂| ≤ D₂ = twoS d i j + twoS d i k − twoS d j k`,
    `|Ω₂| ≤ D₃ = twoS d j k + twoS d i k − twoS d i j`.

    Hypotheses are the six directed relay excesses, paired by chord:
    `(i→j→k, k→j→i)` for `D₁`, `(j→i→k, k→i→j)` for `D₂`, `(i→k→j, j→k→i)` for `D₃`.
    The paper states the bound with the extra experimental demand of relay dominance;
    without it the inequality can fail. -/
theorem relay_dominance_bound (d : Fin 3 → Fin 3 → Int) (i j k : Fin 3)
    (h1 : 0 ≤ twoE d i j k) (h2 : 0 ≤ twoE d k j i)
    (h3 : 0 ≤ twoE d j i k) (h4 : 0 ≤ twoE d k i j)
    (h5 : 0 ≤ twoE d i k j) (h6 : 0 ≤ twoE d j k i) :
    (0 ≤ twoDeltaS d i j k ∧
      -twoDeltaS d i j k ≤ twoOmega d i j k ∧
      twoOmega d i j k ≤ twoDeltaS d i j k) ∧
    (0 ≤ twoS d i j + twoS d i k - twoS d j k ∧
      -(twoS d i j + twoS d i k - twoS d j k) ≤ twoOmega d i j k ∧
      twoOmega d i j k ≤ twoS d i j + twoS d i k - twoS d j k) ∧
    (0 ≤ twoS d j k + twoS d i k - twoS d i j ∧
      -(twoS d j k + twoS d i k - twoS d i j) ≤ twoOmega d i j k ∧
      twoOmega d i j k ≤ twoS d j k + twoS d i k - twoS d i j) := by
  have e1 := twoE_eq_twoDeltaS_add_twoOmega d i j k
  have e2 := twoE_reverse_eq_twoDeltaS_sub_twoOmega d i j k
  -- chord `ij` pair: relays `j→i→k` and `k→i→j` carry the symmetric excess `D₂`.
  have p3 : twoE d j i k
      = (twoS d i j + twoS d i k - twoS d j k) - twoOmega d i j k := by
    simp only [twoE, twoS, twoW, twoOmega]; omega
  have p4 : twoE d k i j
      = (twoS d i j + twoS d i k - twoS d j k) + twoOmega d i j k := by
    simp only [twoE, twoS, twoW, twoOmega]; omega
  -- chord `jk` pair: relays `i→k→j` and `j→k→i` carry the symmetric excess `D₃`.
  have p5 : twoE d i k j
      = (twoS d j k + twoS d i k - twoS d i j) - twoOmega d i j k := by
    simp only [twoE, twoS, twoW, twoOmega]; omega
  have p6 : twoE d j k i
      = (twoS d j k + twoS d i k - twoS d i j) + twoOmega d i j k := by
    simp only [twoE, twoS, twoW, twoOmega]; omega
  refine ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩

/-- Degenerate symmetric comparison (`D₁ = D₂ = D₃ = 0` under the dominance demand)
    forces `Ω₂ = 0`; the converse fails (paper T-P-04 closing remark). -/
theorem twoOmega_zero_of_degenerate_dominance (d : Fin 3 → Fin 3 → Int) (i j k : Fin 3)
    (h1 : 0 ≤ twoE d i j k) (h2 : 0 ≤ twoE d k j i)
    (h3 : 0 ≤ twoE d j i k) (h4 : 0 ≤ twoE d k i j)
    (h5 : 0 ≤ twoE d i k j) (h6 : 0 ≤ twoE d j k i)
    (hd1 : twoDeltaS d i j k = 0) (_hd2 : twoS d i j + twoS d i k - twoS d j k = 0)
    (_hd3 : twoS d j k + twoS d i k - twoS d i j = 0) :
    twoOmega d i j k = 0 := by
  have hb := relay_dominance_bound d i j k h1 h2 h3 h4 h5 h6
  obtain ⟨⟨_, h11, h12⟩, _, _⟩ := hb
  omega

/-! ## 4. Corrected origin shift on the raw decomposition (S6-04) -/

/-- Corrected normalized origin shift (Stage 6 `S6-04`):
    `d(i,j) ↦ d(i,j) + u(j) − u(i)`. -/
def originShift (d : Fin 3 → Fin 3 → Int) (u : Fin 3 → Int) :
    Fin 3 → Fin 3 → Int :=
  fun i j => d i j + u j - u i

/-- The symmetric part is invariant under the origin shift. -/
theorem twoS_originShift_invariant (d : Fin 3 → Fin 3 → Int) (u : Fin 3 → Int)
    (i j : Fin 3) : twoS (originShift d u) i j = twoS d i j := by
  simp only [twoS, originShift]; omega

/-- The antisymmetric part moves by the doubled shift. -/
theorem twoW_originShift (d : Fin 3 → Fin 3 → Int) (u : Fin 3 → Int) (i j : Fin 3) :
    twoW (originShift d u) i j = twoW d i j + 2 * (u j - u i) := by
  simp only [twoW, originShift]; omega

/-- Relay excesses are invariant under the origin shift, so the dominance bound is a
    statement about the gauge-invariant content alone. -/
theorem twoE_originShift_invariant (d : Fin 3 → Fin 3 → Int) (u : Fin 3 → Int)
    (i j k : Fin 3) : twoE (originShift d u) i j k = twoE d i j k := by
  simp only [twoE, originShift]; omega

/-- The doubled antisymmetric relay residual moves exactly by the doubled gauge
    differences, consistently with `twoW_originShift`. -/
theorem twoOmega_originShift (d : Fin 3 → Fin 3 → Int) (u : Fin 3 → Int) (i j k : Fin 3) :
    twoOmega (originShift d u) i j k
      = twoOmega d i j k
        + 2 * (u j - u i) + 2 * (u k - u j) - 2 * (u k - u i) := by
  simp only [twoOmega, twoW_originShift]; omega

end Aleph.RelayGauge
