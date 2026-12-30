import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.Steps

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Proofs₂.NearIdentityTestVectors
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.DeterminantOperators (sS uS)
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

namespace DerivativeWords
theorem orb_unit (φ : AdelicBoundedContinuous k n) (g : GL (Fin n) (EE k)) : orb φ g.val = RightTranslationOperator₂ (jE g) φ := SmoothVectorOrbitMap.orb_unit (pE k n) φ g
theorem orb_zero : orb (0 : AdelicBoundedContinuous k n) = fun _ => 0 := funext fun y => by simp [orb]
theorem smooth_zero_vector : IsSmoothVector₃ (0 : AdelicBoundedContinuous k n) := by rw [IsSmoothVector₃, orb_zero]; exact contDiffOn_const
theorem wd_zero (L : List (ArchimedeanMatrix₂ k n)) : wd L 0 = 0 := by
  induction L with
  | nil => rfl
  | cons X L ih => show der X (wd L 0) = 0; rw [ih, der, orb_zero]; simp
theorem wd_app (L : List (ArchimedeanMatrix₂ k n)) (X φ) : wd (L ++ [X]) φ = wd L (der X φ) := by simp [wd]
theorem der_smul (c : ℝ) (X : ArchimedeanMatrix₂ k n) (φ) : der (c • X) φ = (c : ℂ) • der X φ := by rw [der, map_smul]; rfl
theorem der_sum {ι : Type} (s : Finset ι) (c : ι → ℝ) (X : ι → ArchimedeanMatrix₂ k n) (φ) : der (∑ i ∈ s, c i • X i) φ = ∑ i ∈ s, (c i : ℂ) • der (X i) φ := by
  rw [der, map_sum]; exact Finset.sum_congr rfl fun i _ => der_smul _ _ _
theorem norm_le_of_sobolevBound {r t A} {φ : AdelicBoundedContinuous k (m + 1)} (h : IsSobolevNormLe r t A φ) : ‖φ‖ ≤ A := h [] (by simp) (by simp)
theorem nonneg_of_sobolevBound {r t A} {φ : AdelicBoundedContinuous k (m + 1)} (h : IsSobolevNormLe r t A φ) : 0 ≤ A := (norm_nonneg _).trans (norm_le_of_sobolevBound h)
theorem wordNormBound_mono {r r' t A A'} {φ : AdelicBoundedContinuous k (m + 1)} (h : IsSobolevNormLe r t A φ) (a : r' ≤ r) (b : A ≤ A') : IsSobolevNormLe r' t A' φ := fun L c d => (h L (c.trans a) d).trans b
theorem wordNormBound_zero_of_norm_le {t A} {φ : AdelicBoundedContinuous k (m + 1)} (h : ‖φ‖ ≤ A) : IsSobolevNormLe 0 t A φ := fun L c _ => by
  rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 c)]; exact h
theorem wordNormBound_succ {r t A} {φ : AdelicBoundedContinuous k (m + 1)} (h : ‖φ‖ ≤ A) (h' : ∀ X, ‖X‖ ≤ 1 → IsSobolevNormLe r t A (der (dl t * X) φ)) : IsSobolevNormLe (r + 1) t A φ := fun L c d => by
  rcases L.eq_nil_or_concat' with rfl | ⟨L, X, rfl⟩
  · exact h
  · rw [List.map_append, List.map_singleton, wd_app]
    exact h' X (d X (by simp)) L (by simpa using c) fun Y hY => d Y (by simp [hY])
theorem wordNormBound_deriv_of_norm_le_one {r t A} {φ : AdelicBoundedContinuous k (m + 1)} (h : IsSobolevNormLe (r + 1) t A φ) {X} (hX : ‖X‖ ≤ 1) : IsSobolevNormLe r t A (der (dl t * X) φ) := fun L c d => by
  have := h (L ++ [X]) (by simpa using c) (by simpa [or_imp, forall_and, hX] using d)
  rwa [List.map_append, List.map_singleton, wd_app] at this

variable [AdeleTopologyProperties k] (H : St_lie k)
include H
theorem smooth_wd {φ : AdelicBoundedContinuous k n} (s : IsSmoothVector₃ φ) (L) : IsSmoothVector₃ (wd L φ) := by
  induction L with
  | nil => exact s
  | cons X L ih => exact (H.sm n _ ih).1 X
theorem smooth_orb {φ : AdelicBoundedContinuous k n} (s : IsSmoothVector₃ φ) (y) : IsSmoothVector₃ (orb φ y) := by
  unfold orb; split_ifs
  exacts [(H.sm n φ s).2.1 _, smooth_zero_vector]
theorem wd_lin {φ ψ : AdelicBoundedContinuous k n} (s : IsSmoothVector₃ φ) (s' : IsSmoothVector₃ ψ) (c : ℂ) (L) : wd L (c • φ + ψ) = c • wd L φ + wd L ψ := by
  induction L with
  | nil => rfl
  | cons X L ih => show der X (wd L _) = _; rw [ih]; exact (H.lin n _ _ c (smooth_wd H s L) (smooth_wd H s' L)).2 X
theorem smoothVector_smul₃ {φ : AdelicBoundedContinuous k n} (s : IsSmoothVector₃ φ) (c : ℂ) : IsSmoothVector₃ (c • φ) := by simpa using (H.lin n _ _ c s smooth_zero_vector).1
theorem smoothVector_add₂ {φ ψ : AdelicBoundedContinuous k n} (s : IsSmoothVector₃ φ) (s' : IsSmoothVector₃ ψ) : IsSmoothVector₃ (φ + ψ) := by simpa using (H.lin n _ _ 1 s s').1
theorem wd_smul {φ : AdelicBoundedContinuous k n} (s : IsSmoothVector₃ φ) (c : ℂ) (L) : wd L (c • φ) = c • wd L φ := by simpa [wd_zero] using wd_lin H s smooth_zero_vector c L
theorem wd_add {φ ψ : AdelicBoundedContinuous k n} (s : IsSmoothVector₃ φ) (s' : IsSmoothVector₃ ψ) (L) : wd L (φ + ψ) = wd L φ + wd L ψ := by simpa using wd_lin H s s' 1 L
theorem wd_sum {ι : Type} (s : Finset ι) {φ : ι → AdelicBoundedContinuous k n} (h : ∀ i, IsSmoothVector₃ (φ i)) : IsSmoothVector₃ (∑ i ∈ s, φ i) ∧ ∀ L, wd L (∑ i ∈ s, φ i) = ∑ i ∈ s, wd L (φ i) := by
  induction s using Finset.induction_on with
  | empty => simpa using ⟨smooth_zero_vector, wd_zero⟩
  | insert a s ha ih => simp only [Finset.sum_insert ha]; exact ⟨smoothVector_add₂ H (h a) ih.1, fun L => by rw [wd_add H (h a) ih.1, ih.2]⟩
theorem wordNormBound_smul {r t A} {φ : AdelicBoundedContinuous k (m + 1)} (s : IsSmoothVector₃ φ) (h : IsSobolevNormLe r t A φ) (c : ℂ) : IsSobolevNormLe r t (‖c‖ * A) (c • φ) := fun L a b => by
  rw [wd_smul H s, norm_smul]; exact mul_le_mul_of_nonneg_left (h L a b) (norm_nonneg _)
theorem wordNormBound_add {r t A B} {φ ψ : AdelicBoundedContinuous k (m + 1)} (s : IsSmoothVector₃ φ) (s' : IsSmoothVector₃ ψ) (h : IsSobolevNormLe r t A φ) (h' : IsSobolevNormLe r t B ψ) : IsSobolevNormLe r t (A + B) (φ + ψ) := fun L a b => by
  rw [wd_add H s s']; exact norm_add_le_of_le (h L a b) (h' L a b)
theorem wordNormBound_sum {ι : Type} (s : Finset ι) {r t} {A : ι → ℝ} {φ : ι → AdelicBoundedContinuous k (m + 1)} (h : ∀ i, IsSmoothVector₃ (φ i)) (h' : ∀ i, IsSobolevNormLe r t (A i) (φ i)) :
    IsSobolevNormLe r t (∑ i ∈ s, A i) (∑ i ∈ s, φ i) := fun L a b => by
  rw [(wd_sum H s h).2]; exact norm_sum_le_of_le _ fun i _ => h' i L a b
theorem wordNormBound_deriv {r t A} {φ : AdelicBoundedContinuous k (m + 1)} (s : IsSmoothVector₃ φ) (h : IsSobolevNormLe (r + 1) t A φ) (X) : IsSobolevNormLe r t (‖X‖ * A) (der (dl t * X) φ) := by
  by_cases h0 : X = 0
  · intro L _ _
    simp [h0, der, wd_zero]
  have n0 := norm_ne_zero_iff.2 h0
  have := wordNormBound_smul H ((H.sm _ _ s).1 _) (wordNormBound_deriv_of_norm_le_one h (X := ‖X‖⁻¹ • X) (by simp [norm_smul, n0])) ‖X‖
  rwa [← der_smul, mul_smul_comm, smul_inv_smul₀ n0, norm_real, norm_norm] at this
end DerivativeWords

end GeneralLinearForms.Growth
