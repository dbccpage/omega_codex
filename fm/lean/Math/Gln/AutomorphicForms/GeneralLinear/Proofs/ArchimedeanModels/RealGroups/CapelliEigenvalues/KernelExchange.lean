import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.PlaceEmbedding

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.RealCapelliEigenvalues
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem cpt_lin {κ κ' : Mx n 𝕜 → ℂ} (h : Cpt κ) (h' : Cpt κ') (c : ℂ) : Cpt fun X => κ' X - c * κ X := by
  have hs : tsupport (fun X => κ' X - c * κ X) ⊆ tsupport κ' ∪ tsupport κ := by
    refine closure_minimal (fun X hX => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
    by_contra hn
    rw [mem_union, not_or] at hn
    exact hX (by simp [image_eq_zero_of_notMem_tsupport hn.1, image_eq_zero_of_notMem_tsupport hn.2])
  exact ⟨h'.1.sub (continuous_const.mul h.1), (h'.2.1.isCompact.union h.2.1.isCompact).of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (union_subset h'.2.2 h.2.2)⟩

theorem continuous_groupNorm₂ : Continuous (bn : GL (Fin n) 𝕜 → ℝ) := by
  unfold bn
  refine continuous_const.add (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_)
  refine (continuous_norm.comp ?_).add (continuous_norm.comp ?_)
  · exact (continuous_apply b).comp ((continuous_apply a).comp (Units.continuous_val : Continuous fun x : GL (Fin n) 𝕜 => x.val))
  · exact (continuous_apply b).comp ((continuous_apply a).comp (Units.continuous_coe_inv : Continuous fun x : GL (Fin n) 𝕜 => (x⁻¹).val))

theorem sm_of_smoothAt_jA (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) {v : G k n → ℂ} (hv : SmoothAt (jA A i) v) (g : G k n) : Sm fun x => v (g * jA A i x) := by
  intro x
  obtain ⟨Φ, h1, h2⟩ := hv (g * jA A i x)
  exact ⟨Φ, h1, fun h => by
    rw [← h2 h]
    show v (g * jA A i (x * h)) = _
    rw [map_mul, mul_assoc]⟩

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure]

theorem admissibleKernel_of_compactSupport_matrix {κ : Mx n 𝕜 → ℂ} (h : Cpt κ) : IsRapidlyIntegrableKernel μ fun x : GL (Fin n) 𝕜 => κ x.val :=
  ⟨h.1.comp (show Continuous fun x : GL (Fin n) 𝕜 => (x.val : Mx n 𝕜) from Units.continuous_val), fun r => integrableGL_compactSupport_mul μ κ h _ (continuous_ofReal.comp (continuous_groupNorm₂.pow r))⟩

theorem IG_mul_sub_mul {κ : Mx n 𝕜 → ℂ} (h : Cpt κ) {F F' : GL (Fin n) 𝕜 → ℂ} (hF : Continuous F) (hF' : Continuous F') (c : ℂ) :
    GeneralLinearIntegral μ (fun x => κ x.val * (F' x - c * F x)) = GeneralLinearIntegral μ (fun x => κ x.val * F' x) - c * GeneralLinearIntegral μ fun x => κ x.val * F x := by
  have i1 : Integrable (fun X => κ X * ex0 (fun x => F' x * mw x) X) (muM μ n n) := int1 μ κ h _ (hF'.mul continuous_mw)
  have i2 : Integrable (fun X => κ X * ex0 (fun x => F x * mw x) X) (muM μ n n) := int1 μ κ h _ (hF.mul continuous_mw)
  rw [ig1, ig1, ig1, ← integral_const_mul, ← integral_sub i1 (i2.const_mul c)]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [ex0]; split_ifs <;> ring

theorem groupIntegral_kernel_mul_add {κ : Mx n 𝕜 → ℂ} (h : Cpt κ) {F F' : GL (Fin n) 𝕜 → ℂ} (hF : Continuous F) (hF' : Continuous F') :
    GeneralLinearIntegral μ (fun x => κ x.val * (F' x + F x)) = GeneralLinearIntegral μ (fun x => κ x.val * F' x) + GeneralLinearIntegral μ fun x => κ x.val * F x := by
  have := IG_mul_sub_mul μ h hF hF' (-1)
  simpa [sub_eq_add_neg] using this

theorem IG_sub_mul_mul {κ κ' : Mx n 𝕜 → ℂ} (h : Cpt κ) (h' : Cpt κ') {F : GL (Fin n) 𝕜 → ℂ} (hF : Continuous F) (c : ℂ) :
    GeneralLinearIntegral μ (fun x => (κ' x.val - c * κ x.val) * F x) = GeneralLinearIntegral μ (fun x => κ' x.val * F x) - c * GeneralLinearIntegral μ fun x => κ x.val * F x := by
  have i1 : Integrable (fun X => κ' X * ex0 (fun x => F x * mw x) X) (muM μ n n) := int1 μ κ' h' _ (hF.mul continuous_mw)
  have i2 : Integrable (fun X => κ X * ex0 (fun x => F x * mw x) X) (muM μ n n) := int1 μ κ h _ (hF.mul continuous_mw)
  rw [ig1 μ (fun X => κ' X - c * κ X), ig1, ig1, ← integral_const_mul, ← integral_sub i1 (i2.const_mul c)]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only; ring

theorem groupIntegral_const_mul_left (F : GL (Fin n) 𝕜 → ℂ) (c : ℂ) : GeneralLinearIntegral μ (fun x => c * F x) = c * GeneralLinearIntegral μ F := by
  unfold GeneralLinearIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  simp only [ex0]; split_ifs <;> ring

variable (A : UniformInfinitePlaces k 𝕜 ι) (i : ι)

theorem cJ_const_smul (F : GL (Fin n) 𝕜 → ℂ) (v : G k n → ℂ) (c : ℂ) : cJ μ A i F (c • v) = c • cJ μ A i F v := by
  funext g
  simp only [cJ, Pi.smul_apply, smul_eq_mul]
  rw [← groupIntegral_const_mul_left]; congr 1; funext x; ring

theorem cJ_cJ_eq_iterated_IG (F F' : GL (Fin n) 𝕜 → ℂ) (v : G k n → ℂ) (g : G k n) :
    cJ μ A i F (cJ μ A i F' v) g = GeneralLinearIntegral μ fun x => F x * GeneralLinearIntegral μ fun y => F' y * (fun z => v (g * jA A i z)) (x * y) := by
  simp only [cJ, map_mul, mul_assoc]

variable {D : (GL (Fin n) 𝕜 → ℂ) → GL (Fin n) 𝕜 → ℂ} (hD : InvariantOperatorWithTranspose μ D)

def OperatorAtPlace (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (D : (GL (Fin n) 𝕜 → ℂ) → GL (Fin n) 𝕜 → ℂ) (v : G k n → ℂ) (g : G k n) : ℂ := D (fun x => v (g * jA A i x)) 1

include hD in
theorem operatorAtPlace_mul_archEmbedding (v : G k n → ℂ) (g : G k n) (x : GL (Fin n) 𝕜) : OperatorAtPlace A i D v (g * jA A i x) = D (fun y => v (g * jA A i y)) x := by
  have := hD.lt (fun y => v (g * jA A i y)) x 1
  rw [mul_one] at this
  refine Eq.trans ?_ this
  show D (fun y => v (g * jA A i x * jA A i y)) 1 = D (fun z => v (g * jA A i (x * z))) 1
  congr 1; funext z; rw [map_mul, mul_assoc]

include hD in
theorem exch {κ₁ κ₁' κ₂ κ₂' : Mx n 𝕜 → ℂ} (h₁ : IsSmoothCompactSupportKernel κ₁) (h₁' : IsSmoothCompactSupportKernel κ₁') (h₂ : IsSmoothCompactSupportKernel κ₂) (t₁ : Tr μ D κ₁ κ₁') (t₂ : Tr μ D κ₂ κ₂')
    {v : G k n → ℂ} (hv : SmoothAt (jA A i) v) (g : G k n) :
    cJ μ A i (fun x => κ₁ x.val) (cJ μ A i (fun x => κ₂' x.val) v) g = cJ μ A i (fun x => κ₁' x.val) (cJ μ A i (fun x => κ₂ x.val) v) g := by
  exact (cJ_cJ_eq_iterated_IG μ A i (fun x => κ₁ x.val) (fun x => κ₂' x.val) v g).trans ((key μ hD h₁ h₁' h₂ t₁ t₂ _ (sm_of_smoothAt_jA A i hv g)).trans
    (cJ_cJ_eq_iterated_IG μ A i (fun x => κ₁' x.val) (fun x => κ₂ x.val) v g).symm)

end GeneralLinearForms.Proofs₂.RealCapelliEigenvalues
