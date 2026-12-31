import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.ExtensionByZero
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralHolomorphy
open ArtinGalois.Z ArtinGaloisProofs.StabilizerFiniteness
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma smul_cone {r : ℝ} (hr : 0 < r) {y : X.H} (hy : y ∈ X.cone) : r • y ∈ X.cone := fun σ => by
  rw [Pi.smul_apply, hermitianMatrix_map_smul₃]
  exact (hy σ).smul (by exact_mod_cast hr)

lemma form_smul (x x' : X.H) (r : ℝ) :
    (X.form x (r • x') : X.ι → X.ι → ℂ) = r • (X.form x x' : X.ι → X.ι → ℂ) := by
  funext i j
  simp only [Setup.form, Matrix.of_apply, Pi.smul_apply, hermitianMatrix_map_smul₃, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · rw [Complex.real_smul]; ring
  · simp

lemma hermitianMatrix_zero₅ : hm (0 : Fin N → Fin N → ℝ) = 0 := by ext a b; simp [hermitianMatrix_apply]

lemma dform_fst (x x' v : X.H) (r : ℝ) : X.formDerivative x (r • x') (v, 0) = r • X.formDerivative x x' (v, 0) := by
  funext i j
  simp only [Setup.formDerivative, Pi.smul_apply, Pi.zero_apply, hermitianMatrix_zero₅, hermitianMatrix_map_smul₃, Matrix.zero_apply, zero_mul, zero_sub,
    Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · simp [Complex.real_smul]; ring
  · simp

lemma dform_snd (x x' v : X.H) (r : ℝ) : X.formDerivative x (r • x') (0, v) = X.formDerivative x x' (0, v) := by
  funext i j
  simp only [Setup.formDerivative]
  split_ifs
  · simp only [Pi.zero_apply, hermitianMatrix_zero₅, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_apply, mul_zero, sub_zero]
  · rfl

lemma dform_ev (x x' : X.H) {r : ℝ} (hr : 0 < r) (j : κ X) :
    ‖X.formDerivative x (r • x') (ev X j)‖ ≤ max 1 r * ‖X.formDerivative x x' (ev X j)‖ := by
  simp only [ev]
  rcases X.b₂ j with i | i
  · simp only [Sum.elim_inl]
    rw [dform_fst, norm_smul, Real.norm_of_nonneg hr.le]
    gcongr; exact le_max_right _ _
  · simp only [Sum.elim_inr]
    rw [dform_snd]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)

lemma eta_scale {η : X.ValuedDifferentialForm X.q} (hη : X.Closed false η) {r : ℝ} (hr : 0 < r) {y : X.H} (hy : y ∈ X.cone)
    (a' : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) : η (r • y) a' v = (r⁻¹) ^ X.q • η y a' v := by
  have h := hη.scale r hr y hy a' (fun i => r⁻¹ • v i)
  have e : (fun i => r • (fun i => r⁻¹ • v i) i) = v := by
    funext i; simp [smul_smul, mul_inv_cancel₀ hr.ne']
  rw [show (r • fun i => r⁻¹ • v i) = fun i => r • (fun i => r⁻¹ • v i) i from rfl, e] at h
  rw [h]
  have := (η y a').toContinuousMultilinearMap.map_smul_univ (fun _ => r⁻¹) v
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact this

lemma bdd_on {α : Type} [TopologicalSpace α] {S : Set α} (hS : IsCompact S) {f : α → ℂ} (hf : ContinuousOn f S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ S, ‖f x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hf
  exact ⟨max B 0, le_max_right _ _, fun x hx => (hB x hx).trans (le_max_left _ _)⟩

end ArtinGaloisProofs.ThetaIntegralHolomorphy
