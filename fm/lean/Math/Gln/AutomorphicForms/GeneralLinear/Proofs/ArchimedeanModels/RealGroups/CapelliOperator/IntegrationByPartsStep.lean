import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.TestFunctions

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology Nat ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.LieIntegrationByParts
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.HaarGroupIntegrability GeneralLinearForms.Proofs₂.L_j35 GeneralLinearForms.Proofs₂.GammaFactorGrowth GeneralLinearForms.Proofs₂.RealCapelliEigenvalues GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem cU {κ : Mx n 𝕜 → ℂ} (hκ : Cpt κ) : ∀ x ∈ tsupport κ, x ∈ U n 𝕜 := fun _ hx =>
  ((Matrix.isUnit_iff_isUnit_det _).1 (hκ.2.2 hx)).ne_zero

theorem kU {κ : Mx n 𝕜 → ℂ} (hκ : Cpt κ) {Ψ : Mx n 𝕜 → ℂ} {G : GL (Fin n) 𝕜 → ℂ} (h : ∀ g, G g = Ψ (vl g)) (X : Mx n 𝕜) :
    κ X * ex0 G X = κ X * Ψ X := by
  by_cases hX : X ∈ U n 𝕜
  · rw [extendZero_eq_of_forall_eq h X hX]
  · have : κ X = 0 := image_eq_zero_of_notMem_tsupport fun hx => hX (cU hκ X hx)
    rw [this, zero_mul, zero_mul]

theorem tfD {κ : Mx n 𝕜 → ℂ} (hκ : IsSmoothCompactSupportKernel κ) (v : Mx n 𝕜) : IsSmoothCompactSupportKernel (D v κ) := by
  have hs : ContDiff ℝ ∞ (D v κ) := (hκ.2.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  refine ⟨⟨hs.continuous, hκ.1.2.1.fderiv_apply (𝕜 := ℝ) v, ?_⟩, hs⟩
  exact (tsupport_fderiv_apply_subset ℝ v).trans hκ.1.2.2

theorem testFunction_sub_I_mul_div {κ κ' : Mx n 𝕜 → ℂ} (h : IsSmoothCompactSupportKernel κ) (h' : IsSmoothCompactSupportKernel κ') (c : ℂ) : IsSmoothCompactSupportKernel fun X => (κ X - I * κ' X) / c := by
  have hs : ContDiff ℝ ∞ fun X => (κ X - I * κ' X) / c := (h.2.sub (contDiff_const.mul h'.2)).div_const c
  have sub : tsupport (fun X => (κ X - I * κ' X) / c) ⊆ tsupport κ ∪ tsupport κ' := by
    rw [tsupport, tsupport, tsupport, ← closure_union]
    refine closure_mono fun X hX => ?_
    by_contra hn
    rw [mem_union, not_or, Function.notMem_support, Function.notMem_support] at hn
    exact hX (by simp [hn.1, hn.2])
  refine ⟨⟨hs.continuous, ?_, sub.trans (union_subset h.1.2.2 h'.1.2.2)⟩, hs⟩
  exact (h.1.2.1.isCompact.union h'.1.2.1.isCompact).of_isClosed_subset (isClosed_tsupport _) sub

theorem tfP {κ : Mx n 𝕜 → ℂ} (hκ : IsSmoothCompactSupportKernel κ) (k b : Fin n) : IsSmoothCompactSupportKernel (P k b κ) := testFunction_sub_I_mul_div (tfD hκ _) (tfD hκ _) _

theorem pd_comp_val (κ : Mx n 𝕜 → ℂ) (k b : Fin n) : pd k b (fun y : GL (Fin n) 𝕜 => κ y.val) = fun y => P k b κ y.val := by
  funext g
  rw [partialDeriv_eq_entryDeriv_extendZero]
  exact P_congr (extendZero_eq_of_forall_eq fun _ => rfl) k b (mem_U g)

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure]

theorem integrable_mul_dirDeriv_extendZero {κ : Mx n 𝕜 → ℂ} (hκ : Cpt κ) {F : GL (Fin n) 𝕜 → ℂ} (hF : Sm F) (v : Mx n 𝕜) :
    Integrable (fun X => κ X * D v (ex0 F) X) (muM μ n n) := by
  have hc : Continuous fun g : GL (Fin n) 𝕜 => D v (ex0 F) (vl g) :=
    (contDiffOn_dirDeriv U_open ((smooth_iff_contDiffOn_extendZero F).1 hF) v).continuousOn.comp_continuous (Units.continuous_val : Continuous fun g : GL (Fin n) 𝕜 => g.val) fun g => mem_U g
  exact (int1 μ κ hκ _ hc).congr (Eventually.of_forall fun X => kU hκ (fun _ => rfl) X)

theorem integral_dirDeriv_mul_extendZero_eq_neg {κ : Mx n 𝕜 → ℂ} (hκ : IsSmoothCompactSupportKernel κ) {F : GL (Fin n) 𝕜 → ℂ} (hF : Sm F) (v : Mx n 𝕜) :
    ∫ X, D v κ X * ex0 F X ∂muM μ n n = -∫ X, κ X * D v (ex0 F) X ∂muM μ n n := by
  have := haar (n := n) μ
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := muM μ n n) (f := ex0 F) (g := κ) (v := v)
    ((integrable_mul_dirDeriv_extendZero μ hκ.1 hF v).congr (Eventually.of_forall fun X => mul_comm _ _))
    ((int1 μ _ (tfD hκ v).1 F (continuous_of_smoothGL hF)).congr (Eventually.of_forall fun X => mul_comm _ _))
    ((int1 μ κ hκ.1 F (continuous_of_smoothGL hF)).congr (Eventually.of_forall fun X => mul_comm _ _))
    (fun x hx => dat U_open ((smooth_iff_contDiffOn_extendZero F).1 hF) (cU hκ.1 x hx)) (fun x _ => hκ.2.differentiable (by simp) x)
  simp only [D]
  simp only [mul_comm] at h ⊢
  exact h

theorem stepP {κ : Mx n 𝕜 → ℂ} (hκ : IsSmoothCompactSupportKernel κ) {F : GL (Fin n) 𝕜 → ℂ} (hF : Sm F) (k b : Fin n) :
    ∫ X, P k b κ X * ex0 F X ∂muM μ n n = -∫ X, κ X * P k b (ex0 F) X ∂muM μ n n := by
  have e1 : (fun X => P k b κ X * ex0 F X) = fun X => (D (singleTerm₂ k b 1) κ X * ex0 F X - I * (D (singleTerm₂ k b RCLike.I) κ X * ex0 F X)) / dd 𝕜 := by
    funext X; simp only [MatrixDerivatives.P]; ring
  have e2 : (fun X => κ X * P k b (ex0 F) X) = fun X => (κ X * D (singleTerm₂ k b 1) (ex0 F) X - I * (κ X * D (singleTerm₂ k b RCLike.I) (ex0 F) X)) / dd 𝕜 := by
    funext X; simp only [MatrixDerivatives.P]; ring
  rw [e1, e2, integral_div, integral_div, integral_sub (int1 μ _ (tfD hκ _).1 F (continuous_of_smoothGL hF)) ((int1 μ _ (tfD hκ _).1 F (continuous_of_smoothGL hF)).const_mul I),
    integral_sub (integrable_mul_dirDeriv_extendZero μ hκ.1 hF _) ((integrable_mul_dirDeriv_extendZero μ hκ.1 hF _).const_mul I), integral_const_mul, integral_const_mul, integral_dirDeriv_mul_extendZero_eq_neg μ hκ hF, integral_dirDeriv_mul_extendZero_eq_neg μ hκ hF]
  ring

theorem step {κ : Mx n 𝕜 → ℂ} (hκ : IsSmoothCompactSupportKernel κ) {F : GL (Fin n) 𝕜 → ℂ} (hF : Sm F) (k b : Fin n) :
    ∫ X, ex0 (fun g => pd k b (fun y => κ y.val) g * F g) X ∂muM μ n n = -∫ X, ex0 (fun g => κ g.val * pd k b F g) X ∂muM μ n n := by
  rw [pd_comp_val]
  simp only [extendByZero_kernel_mul]
  rw [stepP μ hκ hF]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  exact (kU hκ.1 (fun g => partialDeriv_eq_entryDeriv_extendZero k b F g) X).symm

end GeneralLinearForms.Proofs₂.LieIntegrationByParts
