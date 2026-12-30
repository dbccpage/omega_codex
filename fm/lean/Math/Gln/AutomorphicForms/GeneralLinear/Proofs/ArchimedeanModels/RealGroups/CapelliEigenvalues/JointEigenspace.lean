import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.EigenvectorExistence

open NumberField Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.RealCapelliEigenvalues
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.WhittakerRays GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {k : Type} [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι]
variable (A : UniformInfinitePlaces k 𝕜 ι) {f : Form k} {M : (Ad k)ˣ} {𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)} (hCS : IsClosedInvariantFormSpace f M 𝒰)
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [hμ : μ.IsAddHaarMeasure]
variable (β : ι → Mx f.n 𝕜 → ℝ) (c : ι → ℂ)

def IsJointEigenvector (𝒰 : Submodule ℂ (AdelicBoundedContinuous k f.n)) (v : AdelicBoundedContinuous k f.n) : Prop :=
  v ∈ 𝒰 ∧ ∀ i, cJ μ A i (fun x => (β i x.val : ℂ)) v = c i • (v : G k f.n → ℂ)

theorem TF_ofReal_of_KJ {n : ℕ} {b : Mx n 𝕜 → ℝ} (h : IsSymmetricBumpKernel b) : IsSmoothCompactSupportKernel fun X => (b X : ℂ) := ⟨h.1, Complex.ofRealCLM.contDiff.comp h.2.1⟩

theorem coe_smul_boundedContinuous {n : ℕ} (a : ℂ) (x : AdelicBoundedContinuous k n) : ((a • x : AdelicBoundedContinuous k n) : G k n → ℂ) = a • (x : G k n → ℂ) := rfl

variable (hβ : ∀ i, IsSymmetricBumpKernel (β i) ∧ c i ≠ 0)

include hCS hβ in
theorem ES_of_mem_span (v : AdelicBoundedContinuous k f.n) (hv : v ∈ Submodule.span ℂ {v | IsJointEigenvector A μ β c 𝒰 v}) : IsJointEigenvector A μ β c 𝒰 v := by
  induction hv using Submodule.span_induction with
  | mem x h => exact h
  | zero =>
    refine ⟨𝒰.zero_mem, fun i => ?_⟩
    have e : ((0 : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) = (0 : ℂ) • ((0 : AdelicBoundedContinuous k f.n) : G k f.n → ℂ) := by simp
    rw [e, cJ_const_smul]; simp
  | add x y _ _ hx hy =>
    refine ⟨𝒰.add_mem hx.1 hy.1, fun i => ?_⟩
    rw [BoundedContinuousFunction.coe_add, cJ_add_of_mem A hCS μ (TF_ofReal_of_KJ (hβ i).1).1 i hx.1 hy.1, hx.2 i, hy.2 i, smul_add]
  | smul a x _ hx =>
    refine ⟨𝒰.smul_mem a hx.1, fun i => ?_⟩
    rw [coe_smul_boundedContinuous, cJ_const_smul, hx.2 i, smul_comm]

theorem foldr_placeConvolution_eq_prod_smul {v : AdelicBoundedContinuous k f.n} (hv : IsJointEigenvector A μ β c 𝒰 v) (l : List ι) :
    l.foldr (fun i w => cJ μ A i (fun x => (β i x.val : ℂ)) w) (v : G k f.n → ℂ) = (l.map c).prod • (v : G k f.n → ℂ) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons]
    rw [ih, cJ_const_smul, hv.2 i, smul_smul, mul_comm]

include hCS hβ in
theorem smoothAt_of_isJointEigenvector (hS : BumpProductMapsToSmoothVectors) {v : AdelicBoundedContinuous k f.n} (hv : IsJointEigenvector A μ β c 𝒰 v) (i : ι) : SmoothAt (jA A i) (v : G k f.n → ℂ) := by
  obtain ⟨v', -, e, -, hA⟩ := hS k 𝕜 μ ι A f M 𝒰 hμ hCS β (fun i => (hβ i).1) v hv.1
  have h1 : SmoothAt (jA A i) (v' : G k f.n → ℂ) := (hA []).2.2 i
  have hP : ((Finset.univ : Finset ι).toList.map c).prod ≠ 0 := by
    refine List.prod_ne_zero fun h => ?_
    obtain ⟨j, -, hj⟩ := List.mem_map.1 h
    exact (hβ j).2 hj
  have e2 : (v' : G k f.n → ℂ) = ((Finset.univ : Finset ι).toList.map c).prod • (v : G k f.n → ℂ) := e.trans (foldr_placeConvolution_eq_prod_smul A μ β c hv _)
  have e3 : (v : G k f.n → ℂ) = (((Finset.univ : Finset ι).toList.map c).prod)⁻¹ • (v' : G k f.n → ℂ) := by
    rw [e2, smul_smul, inv_mul_cancel₀ hP, one_smul]
  rw [e3]
  exact smoothAt_const_smul _ _ h1

variable {D : (GL (Fin f.n) 𝕜 → ℂ) → GL (Fin f.n) 𝕜 → ℂ} (hD : InvariantOperatorWithTranspose μ D)

include hCS hβ hD in
theorem pres (hU : KernelOperatorPreservesInvariantSpace) (hS : BumpProductMapsToSmoothVectors) (i : ι) {β' : Mx f.n 𝕜 → ℂ} (hβ' : IsSmoothCompactSupportKernel β') (t : Tr μ D (fun X => (β i X : ℂ)) β')
    {v : AdelicBoundedContinuous k f.n} (hv : IsJointEigenvector A μ β c 𝒰 v) :
    ∃ v', IsJointEigenvector A μ β c 𝒰 v' ∧ (v' : G k f.n → ℂ) = (c i)⁻¹ • cJ μ A i (fun x => β' x.val) v ∧ (v' : G k f.n → ℂ) = OperatorAtPlace A i D v := by
  have hs := smoothAt_of_isJointEigenvector A hCS μ β c hβ hS hv i
  have hb := TF_ofReal_of_KJ (hβ i).1
  obtain ⟨v₁, h1, e1⟩ := (hU k 𝕜 μ ι A f M 𝒰 hμ hCS i (fun x => β' x.val) (admissibleKernel_of_compactSupport_matrix μ hβ'.1) v hv.1).1
  have ec : ((c i)⁻¹ • v₁ : AdelicBoundedContinuous k f.n) = ((c i)⁻¹ • cJ μ A i (fun x => β' x.val) v : G k f.n → ℂ) := by
    rw [coe_smul_boundedContinuous, e1]
  refine ⟨(c i)⁻¹ • v₁, ⟨𝒰.smul_mem _ h1, fun l => ?_⟩, ec, ?_⟩
  · rw [ec, cJ_const_smul, smul_comm]
    congr 1
    by_cases hl : l = i
    · subst hl
      funext g
      rw [exch μ A l hD hb hβ' hb t t hs g, hv.2 l, cJ_const_smul]
    · rw [cJ_cJ_comm_of_mem A hCS μ (TF_ofReal_of_KJ (hβ l).1).1 hβ'.1 hl hv.1, hv.2 l, cJ_const_smul]
  · rw [ec]
    funext g
    set W : GL (Fin f.n) 𝕜 → ℂ := fun z => v (g * jA A i z) with hW
    have hWs : Sm W := sm_of_smoothAt_jA A i hs g
    have hc1 : Continuous fun x => v₁ (g * jA A i x) := cont_1 A hCS h1 i g
    have h0 : v₁ (g * jA A i 1) - c i * D W 1 = 0 := by
      refine testElement μ (fun x => v₁ (g * jA A i x) - c i * D W x) (hc1.sub (continuous_const.mul (continuous_of_smoothGL (hD.sm W hWs)))) fun κ hκ => ?_
      obtain ⟨κ', hκ', tκ⟩ := hD.tr κ hκ
      rw [IG_mul_sub_mul μ hκ.1 (continuous_of_smoothGL (hD.sm W hWs)) hc1, tκ W hWs]
      have e2 := exch μ A i hD hκ hκ' hb tκ t hs g
      rw [hv.2 i, cJ_const_smul, ← e1] at e2
      exact sub_eq_zero.2 e2
    rw [map_one, mul_one] at h0
    have h2 : cJ μ A i (fun x => β' x.val) v g = c i * D W 1 := by rw [← e1]; exact sub_eq_zero.1 h0
    simp only [Pi.smul_apply, smul_eq_mul, h2, OperatorAtPlace]
    rw [← mul_assoc, inv_mul_cancel₀ (hβ i).2, one_mul]

end GeneralLinearForms.Proofs₂.RealCapelliEigenvalues
