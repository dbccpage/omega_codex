import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.KernelExchange

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.RealCapelliEigenvalues
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.WhittakerRays GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι]
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [hμ : μ.IsAddHaarMeasure] (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (f : Form k)
variable {D : (GL (Fin f.n) 𝕜 → ℂ) → GL (Fin f.n) 𝕜 → ℂ} (hD : InvariantOperatorWithTranspose μ D)

include hD in
theorem kill {w : G k f.n → ℂ} (hs : SmoothAt (jA A i) w) (l : ℂ) (he : ∀ g, OperatorAtPlace A i D w g = l * w g)
    {κ κ' : Mx f.n 𝕜 → ℂ} (hκ : IsSmoothCompactSupportKernel κ) (hκ' : IsSmoothCompactSupportKernel κ') (t : Tr μ D κ κ') (g' g : G k f.n) :
    cJ μ A i (fun x => κ' x.val - l * κ x.val) (fun y => w (y * g')) g = 0 := by
  obtain ⟨y, h, rfl, hc⟩ := split A i g'
  set W : GL (Fin f.n) 𝕜 → ℂ := fun z => w (g * h * jA A i z) with hW
  have hWs : Sm W := sm_of_smoothAt_jA A i hs (g * h)
  have e0 : ∀ x, w (g * jA A i x * (h * jA A i y)) = W (x * y) := fun x => by
    simp only [hW, map_mul]
    congr 1
    rw [mul_assoc g, ← mul_assoc (jA A i x), ← hc x]; simp only [mul_assoc]
  have e1 : ∀ z, D W z = l * W z := fun z => by rw [← operatorAtPlace_mul_archEmbedding μ A i hD, he]
  simp only [cJ, e0]
  rw [IG_sub_mul_mul μ hκ.1 hκ'.1 (continuous_of_smoothGL (smoothGL_mul_right hWs y)), ← t _ (smoothGL_mul_right hWs y)]
  simp only [hD.rt W hWs, e1]
  rw [← groupIntegral_const_mul_left, sub_eq_zero]
  congr 1; funext x; ring

include hD in
theorem spread (hT : KernelAnnihilationTransfer) {w : G k f.n → ℂ} (hc : InCuspidalClass f w) (hs : SmoothAt (jA A i) w) (l : ℂ) (he : ∀ g, OperatorAtPlace A i D w g = l * w g)
    (v : G k f.n → ℂ) (hv : InCuspidalClass f v) (hsv : SmoothAt (jA A i) v) (g : G k f.n) : OperatorAtPlace A i D v g = l * v g := by
  set W : GL (Fin f.n) 𝕜 → ℂ := fun z => v (g * jA A i z) with hW
  have hWs : Sm W := sm_of_smoothAt_jA A i hsv g
  have h1 : D W 1 - l * W 1 = 0 := by
    refine testElement μ (fun x => D W x - l * W x) ((continuous_of_smoothGL (hD.sm W hWs)).sub (continuous_const.mul (continuous_of_smoothGL hWs))) fun κ hκ => ?_
    obtain ⟨κ', hκ', t⟩ := hD.tr κ hκ
    have h2 := hT k 𝕜 μ ι A f hμ i (fun x => κ' x.val - l * κ x.val) w (admissibleKernel_of_compactSupport_matrix μ (cpt_lin hκ.1 hκ'.1 l)) hc
      (kill μ A i f hD hs l he hκ hκ' t) v hv g
    simp only [cJ] at h2
    rw [IG_sub_mul_mul μ hκ.1 hκ'.1 (continuous_of_smoothGL hWs)] at h2
    rw [IG_mul_sub_mul μ hκ.1 (continuous_of_smoothGL hWs) (continuous_of_smoothGL (hD.sm W hWs)), t W hWs]
    exact h2
  have h3 : W 1 = v g := by simp [hW]
  rw [h3] at h1
  exact sub_eq_zero.1 h1

end GeneralLinearForms.Proofs₂.RealCapelliEigenvalues
