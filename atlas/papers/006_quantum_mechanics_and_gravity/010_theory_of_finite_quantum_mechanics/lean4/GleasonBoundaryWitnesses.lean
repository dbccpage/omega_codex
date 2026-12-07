import GleasonContinuumShadow
import GleasonContinuumDevelopment

/-!
# Two boundary witnesses for the Gleason continuum modules

AuthorityEffect: None.

Both results mark where an inference stronger than the proved theorems fails. Neither refutes
a theorem of `GleasonContinuumShadow` or `GleasonContinuumDevelopment`.

1. **Bounded tomography readings do not certify positivity.** `tomography_approx_nonneg_of_nineRayClose`
   gives the lower bound `-27 ε` for a form decoded from readings within `ε` of a positive form.
   `psdWitnessProfile` changes one reading of the pure state `diag(1, 0, 0)` by `1/100`. All nine
   readings stay in `[0, 1]`, the decoded form has trace `1` and reproduces the nine readings exactly,
   and its Rayleigh quotient on the ray `(0, 1, -i)` is `-1/100`. So readings in `[0, 1]` plus trace
   `1` are not a positivity certificate; a consumer that needs a state must check positivity or carry
   the slack.

2. **Tightness of each member does not make a family uniformly tight.** `IsTightState` is a property
   of one weight sequence. `IsUniformlyTightFamily` asks for one cutoff `N` that works for every
   member `k`. With `geomWeight n = (1/2)^(n+1)`:
   * `fixedEscapeFamily k = 3/4 geomWeight + 1/4 δ_k`: every member is tight, the family is not
     uniformly tight (at cutoff `N`, member `k = N` keeps at most `3/4` of its trace inside).
   * `shrinkingEscapeFamily k = (1 - 2^-k) geomWeight + 2^-k δ_k`: uniformly tight, with
     `1 - 2 * (1/2)^N ≤ compressionTrace (shrinkingEscapeFamily k) N` for every `k`.

   Trace preservation in a limit under coordinatewise convergence plus uniform tightness is not
   proved here.
-/

namespace BornFinite.BoundaryWitnesses

open BornFinite BornFinite.GaussRat BornFinite.GaussianFrames BornFinite.GaussianTomography
open BornFinite.ContinuumShadow BornFinite.ContinuumDevelopment
open scoped BigOperators

/-! ### 1. A perturbed tomography profile whose decoded form is not positive -/

/-- The nine anchor readings of the pure state `diag(1, 0, 0)`, in `anchorRay` order. -/
def pureStateProfile : Fin 9 → ℚ :=
  ![1, 0, 0, 1/2, 1/2, 0, 1/2, 1/2, 0]

/-- `pureStateProfile` with only the ninth reading (anchor `e₂ + i e₃`) moved from `0` to `1/100`. -/
def psdWitnessProfile : Fin 9 → ℚ :=
  ![1, 0, 0, 1/2, 1/2, 0, 1/2, 1/2, 1/100]

/-- The ray `(0, 1, -i)`. -/
def psdWitnessRay : GVec := ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩⟩

theorem psdWitnessRay_nonZero : psdWitnessRay.NonZero := by
  right; left
  simp [psdWitnessRay, GaussRat.ext_iff]

/-- The two profiles differ by at most `1/100` at every anchor. -/
theorem psdWitness_close (i : Fin 9) :
    |pureStateProfile i - psdWitnessProfile i| ≤ 1 / 100 := by
  fin_cases i <;> norm_num [pureStateProfile, psdWitnessProfile, abs_le]

/-- Every reading of the perturbed profile lies in `[0, 1]`. -/
theorem psdWitness_readings_mem_unit (i : Fin 9) :
    0 ≤ psdWitnessProfile i ∧ psdWitnessProfile i ≤ 1 := by
  fin_cases i <;> norm_num [psdWitnessProfile]

/-- The decoded form of the perturbed profile has trace exactly `1`. -/
theorem psdWitness_trace : (decodeNineRayProfile psdWitnessProfile).tr = 1 := by
  norm_num [decodeNineRayProfile, psdWitnessProfile, HermForm3.tr]

/-- The decoded form reproduces each of the nine readings on its anchor ray. -/
theorem psdWitness_reproduces_readings (i : Fin 9) :
    quadRay (decodeNineRayProfile psdWitnessProfile) (anchorRay i) = psdWitnessProfile i := by
  fin_cases i <;>
    norm_num [quadRay, quadNum, normSqVec, decodeNineRayProfile, psdWitnessProfile, anchorRay,
      tomo_e1, tomo_e2, tomo_e3, tomo_e12, tomo_e13, tomo_e23, tomo_e12i, tomo_e13i, tomo_e23i,
      gv, GaussRat.normSq]

/-- On the ray `(0, 1, -i)` the decoded form has Rayleigh quotient `-1/100 < 0`. -/
theorem psdWitness_negative_ray :
    quadRay (decodeNineRayProfile psdWitnessProfile) psdWitnessRay = -1 / 100 := by
  norm_num [quadRay, quadNum, normSqVec, decodeNineRayProfile, psdWitnessProfile, psdWitnessRay,
    GaussRat.normSq]

/-- The unperturbed profile decodes to `diag(1, 0, 0)`, whose Rayleigh quotient is nonnegative on
every nonzero ray. -/
theorem pureState_nonneg {v : GVec} (hv : v.NonZero) :
    0 ≤ quadRay (decodeNineRayProfile pureStateProfile) v := by
  have hn : 0 < normSqVec v := normSqVec_pos_of_nonZero hv
  have hq : quadNum (decodeNineRayProfile pureStateProfile) v = v.x.normSq := by
    norm_num [quadNum, decodeNineRayProfile, pureStateProfile]
  rw [quadRay, hq]
  exact div_nonneg (by unfold GaussRat.normSq; positivity) hn.le

/-- Readings in `[0, 1]`, trace `1` and exact reproduction of all nine readings do not imply a
nonnegative decoded form. The value `-1/100` is within the proved bound `-27 * (1/100)`. -/
theorem bounded_readings_do_not_certify_positivity :
    (∀ i, |pureStateProfile i - psdWitnessProfile i| ≤ 1 / 100) ∧
    (∀ i, 0 ≤ psdWitnessProfile i ∧ psdWitnessProfile i ≤ 1) ∧
    (decodeNineRayProfile psdWitnessProfile).tr = 1 ∧
    (∀ i, quadRay (decodeNineRayProfile psdWitnessProfile) (anchorRay i) = psdWitnessProfile i) ∧
    psdWitnessRay.NonZero ∧
    quadRay (decodeNineRayProfile psdWitnessProfile) psdWitnessRay < 0 ∧
    -(27 * (1 / 100 : ℚ)) ≤ quadRay (decodeNineRayProfile psdWitnessProfile) psdWitnessRay := by
  refine ⟨psdWitness_close, psdWitness_readings_mem_unit, psdWitness_trace,
    psdWitness_reproduces_readings, psdWitnessRay_nonZero, ?_, ?_⟩ <;>
    rw [psdWitness_negative_ray] <;> norm_num

/-! ### 2. Uniform tightness of a family of weight sequences -/

/-- A family `w k` of weight sequences is uniformly tight when one cutoff works for every member:
`∀ ε > 0, ∃ N, ∀ k, 1 - ε ≤ compressionTrace (w k) N`. -/
def IsUniformlyTightFamily (w : ℕ → ℕ → ℝ) : Prop :=
  (∀ k n : ℕ, 0 ≤ w k n) ∧
  (∀ k N : ℕ, compressionTrace (w k) N ≤ 1) ∧
  (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k : ℕ, 1 - ε ≤ compressionTrace (w k) N)

/-- A uniformly tight family has tight members. -/
theorem IsUniformlyTightFamily.member_tight {w : ℕ → ℕ → ℝ} (h : IsUniformlyTightFamily w)
    (k : ℕ) : IsTightState (w k) := by
  refine ⟨h.1 k, h.2.1 k, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h.2.2 ε hε
  exact ⟨N, hN k⟩

/-- The geometric weights `(1/2)^(n+1)`. -/
noncomputable def geomWeight (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

theorem geomWeight_nonneg (n : ℕ) : 0 ≤ geomWeight n := by
  unfold geomWeight; positivity

theorem compressionTrace_geomWeight (N : ℕ) :
    compressionTrace geomWeight N = 1 - (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero => simp [compressionTrace]
  | succ N ih =>
    rw [compressionTrace, Finset.sum_range_succ, ← compressionTrace, ih, geomWeight, pow_succ]
    ring

theorem compressionTrace_basisEscapeState (k N : ℕ) :
    compressionTrace (basisEscapeState k) N = if k < N then 1 else 0 := by
  unfold compressionTrace basisEscapeState
  rw [Finset.sum_ite_eq' (Finset.range N) k (fun _ => (1 : ℝ))]
  simp [Finset.mem_range]

/-- `3/4 geomWeight + 1/4 δ_k`: a quarter of the trace sits on the basis vector `e_k`. -/
noncomputable def fixedEscapeFamily (k n : ℕ) : ℝ :=
  3 / 4 * geomWeight n + 1 / 4 * basisEscapeState k n

/-- `(1 - 2^-k) geomWeight + 2^-k δ_k`: the escaping part shrinks with `k`. -/
noncomputable def shrinkingEscapeFamily (k n : ℕ) : ℝ :=
  (1 - (1 / 2 : ℝ) ^ k) * geomWeight n + (1 / 2 : ℝ) ^ k * basisEscapeState k n

theorem compressionTrace_fixedEscapeFamily (k N : ℕ) :
    compressionTrace (fixedEscapeFamily k) N =
      3 / 4 * (1 - (1 / 2 : ℝ) ^ N) + 1 / 4 * (if k < N then 1 else 0) := by
  show compressionTrace (fun n => 3 / 4 * geomWeight n + 1 / 4 * basisEscapeState k n) N = _
  rw [show compressionTrace (fun n => 3 / 4 * geomWeight n + 1 / 4 * basisEscapeState k n) N =
      3 / 4 * compressionTrace geomWeight N + 1 / 4 * compressionTrace (basisEscapeState k) N by
    unfold compressionTrace; rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum],
    compressionTrace_geomWeight, compressionTrace_basisEscapeState]

theorem compressionTrace_shrinkingEscapeFamily (k N : ℕ) :
    compressionTrace (shrinkingEscapeFamily k) N =
      (1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ N) +
        (1 / 2 : ℝ) ^ k * (if k < N then 1 else 0) := by
  show compressionTrace (fun n => (1 - (1 / 2 : ℝ) ^ k) * geomWeight n +
    (1 / 2 : ℝ) ^ k * basisEscapeState k n) N = _
  rw [show compressionTrace (fun n => (1 - (1 / 2 : ℝ) ^ k) * geomWeight n +
      (1 / 2 : ℝ) ^ k * basisEscapeState k n) N =
      (1 - (1 / 2 : ℝ) ^ k) * compressionTrace geomWeight N +
        (1 / 2 : ℝ) ^ k * compressionTrace (basisEscapeState k) N by
    unfold compressionTrace; rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum],
    compressionTrace_geomWeight, compressionTrace_basisEscapeState]

private theorem half_pow_mem (m : ℕ) : 0 ≤ (1 / 2 : ℝ) ^ m ∧ (1 / 2 : ℝ) ^ m ≤ 1 :=
  ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

/-- Every member of `fixedEscapeFamily` is tight. -/
theorem fixedEscapeFamily_member_tight (k : ℕ) : IsTightState (fixedEscapeFamily k) := by
  refine ⟨fun n => ?_, fun N => ?_, fun ε hε => ?_⟩
  · unfold fixedEscapeFamily
    have := geomWeight_nonneg n
    have := basisEscapeState_nonneg k n
    positivity
  · rw [compressionTrace_fixedEscapeFamily]
    have := (half_pow_mem N).1
    split_ifs <;> linarith
  · obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨max M (k + 1), ?_⟩
    have hkM : k < max M (k + 1) := by omega
    simp only [compressionTrace_fixedEscapeFamily, hkM, ↓reduceIte]
    have hle : (1 / 2 : ℝ) ^ max M (k + 1) ≤ (1 / 2 : ℝ) ^ M :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
    nlinarith

/-- `fixedEscapeFamily` is not uniformly tight: at every cutoff `N`, the member `k = N` keeps at
most `3/4` of its trace inside, so `ε = 1/8` has no uniform cutoff. -/
theorem fixedEscapeFamily_not_uniformlyTight : ¬ IsUniformlyTightFamily fixedEscapeFamily := by
  rintro ⟨-, -, h⟩
  obtain ⟨N, hN⟩ := h (1 / 8) (by norm_num)
  have hk := hN N
  simp only [compressionTrace_fixedEscapeFamily, lt_irrefl, ↓reduceIte] at hk
  have := (half_pow_mem N).1
  linarith

/-- The uniform bound for `shrinkingEscapeFamily`: `1 - 2 * (1/2)^N ≤ compressionTrace` for every
member `k` and cutoff `N`. -/
theorem shrinkingEscapeFamily_uniform_bound (k N : ℕ) :
    1 - 2 * (1 / 2 : ℝ) ^ N ≤ compressionTrace (shrinkingEscapeFamily k) N := by
  rw [compressionTrace_shrinkingEscapeFamily]
  obtain ⟨ha0, ha1⟩ := half_pow_mem k
  obtain ⟨hb0, hb1⟩ := half_pow_mem N
  split_ifs with hkN
  · nlinarith [mul_nonneg ha0 hb0]
  · have hab : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    nlinarith [mul_nonneg ha0 hb0]

/-- `shrinkingEscapeFamily` is uniformly tight. -/
theorem shrinkingEscapeFamily_uniformlyTight : IsUniformlyTightFamily shrinkingEscapeFamily := by
  refine ⟨fun k n => ?_, fun k N => ?_, fun ε hε => ?_⟩
  · unfold shrinkingEscapeFamily
    obtain ⟨ha0, ha1⟩ := half_pow_mem k
    have := geomWeight_nonneg n
    have := basisEscapeState_nonneg k n
    have : 0 ≤ 1 - (1 / 2 : ℝ) ^ k := by linarith
    positivity
  · rw [compressionTrace_shrinkingEscapeFamily]
    obtain ⟨ha0, ha1⟩ := half_pow_mem k
    obtain ⟨hb0, hb1⟩ := half_pow_mem N
    split_ifs <;> nlinarith [mul_nonneg ha0 hb0]
  · obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < ε / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨M, fun k => by have := shrinkingEscapeFamily_uniform_bound k M; linarith⟩

/-- Summary: tight members do not give a uniformly tight family, and the two families separate the
notions. -/
theorem tightness_separation :
    (∀ k, IsTightState (fixedEscapeFamily k)) ∧ ¬ IsUniformlyTightFamily fixedEscapeFamily ∧
    IsUniformlyTightFamily shrinkingEscapeFamily :=
  ⟨fixedEscapeFamily_member_tight, fixedEscapeFamily_not_uniformlyTight,
    shrinkingEscapeFamily_uniformlyTight⟩

end BornFinite.BoundaryWitnesses

#print axioms BornFinite.BoundaryWitnesses.bounded_readings_do_not_certify_positivity
#print axioms BornFinite.BoundaryWitnesses.tightness_separation
