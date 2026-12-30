import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.PrincipalGenerator

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem tmul_mul_mem_rationalTensors {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C₁ C₂ : Cv K Ω)
    (L : IntermediateField K Ω) {ψ : C₁.F} {ψ' : C₂.F} (hψ : ψ ∈ C₁.FunctionSubfieldOver L) (hψ' : ψ' ∈ C₂.FunctionSubfieldOver L)
    {x : TensorFunctionField C₁ C₂} (hx : x ∈ RationalTensorSubgroup C₁ C₂ L) : (ψ ⊗ₜ[Ω] ψ') * x ∈ RationalTensorSubgroup C₁ C₂ L := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨f, hf, f', hf', rfl⟩ := hx
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact AddSubgroup.subset_closure ⟨_, mul_mem hψ hf, _, mul_mem hψ' hf', rfl⟩
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
  | neg x _ h1 => rw [mul_neg]; exact neg_mem h1

theorem rationalTensors_mono {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C₁ C₂ : Cv K Ω)
    {L₁ L₂ : IntermediateField K Ω} (hle : L₁ ≤ L₂) : RationalTensorSubgroup C₁ C₂ L₁ ≤ RationalTensorSubgroup C₁ C₂ L₂ := by
  refine AddSubgroup.closure_mono ?_
  rintro t ⟨f, hf, f', hf', rfl⟩
  exact ⟨f, FL_le_FL_of_le₂ C₁ hle hf, f', FL_le_FL_of_le₂ C₂ hle hf', rfl⟩

theorem sectionsSpannedByRationalPart_of_multiplication (hPp : MultiplicationByIntegerProperty) : SectionsSpannedByRationalPart := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT C₁ C₂ S U hS hG L hL hG2 a D e₁ e₂ c₁ c₂ hgen fa hk₁ hk₂
    hFL
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hC₁ : C₁.IsCurveModel := hS.1
  have hC₂ : C₂.IsCurveModel := hS.2.1
  have hπ₁ := hS.2.2.1
  have hπ₂ := hS.2.2.2.1
  have hgen' : T.Gen h (k0 K k Ω) (p • a) := PadicSections.G.DegreeGenericProof.degreeGenericPoint_of hPp p K k Ω hp hU h T hT a hgen
  have fpa : T.IsFixedOverSubfield L (p • a) := fixedPoint_nsmul T L a p fa
  obtain ⟨e₁', e₂', hk₁', hk₂', hFL'⟩ := telescopedSectionsRational_holds p K k Ω hp hU h T hT C₁ C₂ S U hS hG L hL hG2 a D
    e₁ e₂ c₁ c₂ hgen fa hk₁ hk₂ hFL
  have hK2p : K2 T S.π₁ S.π₂ (p • a) (p • D) := ⟨⟨e₁', _, hk₁'⟩, ⟨e₂', _, hk₂'⟩⟩
  obtain ⟨-, Ds, hK2s, hDs1, hDs2, hspan⟩ := hG.2 (p • a) hgen'
  have hQ := qa_le_of_fx p K k Ω hp hU h T hT hL fpa
  obtain ⟨G₁, hG₁, hpt₁, -⟩ := placeDivisorFifthStatement_of rationalDivisorDifference_holds p K k Ω hp hU C₁ hC₁ L
  obtain ⟨G₂, hG₂, hpt₂, -⟩ := placeDivisorFifthStatement_of rationalDivisorDifference_holds p K k Ω hp hU C₂ hC₂ L
  have hE₁G : Ds.1 - (p • D).1 ∈ G₁ := by
    refine sub_mem ((hG₁ _).2 (rational_divisors_mono C₁ hQ hDs1)) ?_
    refine mem_addSubgroup_of_support_rational C₁ L G₁ hpt₁ (fun V hV => ?_)
    exact rational_place_of_mem_support p K k Ω hp hU C₁ hC₁ h T hT S.π₁ hL hk₁' (fun b hb => (hFL' b hb).1)
      (Finsupp.mem_support_iff.1 hV)
  have hE₂G : Ds.2 - (p • D).2 ∈ G₂ := by
    refine sub_mem ((hG₂ _).2 (rational_divisors_mono C₂ hQ hDs2)) ?_
    refine mem_addSubgroup_of_support_rational C₂ L G₂ hpt₂ (fun V hV => ?_)
    exact rational_place_of_mem_support p K k Ω hp hU C₂ hC₂ h T hT S.π₂ hL hk₂' (fun b hb => (hFL' b hb).2)
      (Finsupp.mem_support_iff.1 hV)
  have hO₁ : C₁.IsSpannedOverSubfield L (B.LSp (Ds.1 - (p • D).1)) := by
    have := (hG₁ _).1 hE₁G 0
    rwa [show C₁.nInf 0 = 0 by simp [Cv.nInf], add_zero] at this
  have hO₂ : C₂.IsSpannedOverSubfield L (B.LSp (Ds.2 - (p • D).2)) := by
    have := (hG₂ _).1 hE₂G 0
    rwa [show C₂.nInf 0 = 0 by simp [Cv.nInf], add_zero] at this
  have hP₁ : Ds.1 - (p • D).1 ∈ B.Prin Ω C₁.F :=
    ((thetaPullback_class_holds p K k Ω hp hU C₁ hC₁ h T hT S.π₁ hπ₁ (p • a) Ds.1 hK2s.1).2 _).1 hK2p.1
  have hP₂ : Ds.2 - (p • D).2 ∈ B.Prin Ω C₂.F :=
    ((thetaPullback_class_holds p K k Ω hp hU C₂ hC₂ h T hT S.π₂ hπ₂ (p • a) Ds.2 hK2s.2).2 _).1 hK2p.2
  obtain ⟨ψ₁, hψ₁L, hψ₁0, hψ₁⟩ := exists_rational_generator_principal C₁ hC₁ hP₁ hO₁
  obtain ⟨ψ₂, hψ₂L, hψ₂0, hψ₂⟩ := exists_rational_generator_principal C₂ hC₂ hP₂ hO₂
  have hfwd := (hG.1 (p • a) Ds hgen' hK2s).2.2.1 ψ₁ ψ₂ (Ds.1 - (p • D).1, Ds.2 - (p • D).2)
    hψ₁0 hψ₂0 hψ₁ hψ₂
  have hbwd := (hG.1 (p • a) (p • D) hgen' hK2p).2.2.1 ψ₁⁻¹ ψ₂⁻¹
    (-(Ds.1 - (p • D).1), -(Ds.2 - (p • D).2)) (inv_ne_zero hψ₁0) (inv_ne_zero hψ₂0)
    (DivisorOfProductInverse.divOf_inv hψ₁) (DivisorOfProductInverse.divOf_inv hψ₂)
  have e1 : Ds - (Ds.1 - (p • D).1, Ds.2 - (p • D).2) = p • D := by
    ext1 <;> simp
  have e2 : p • D - (-(Ds.1 - (p • D).1), -(Ds.2 - (p • D).2)) = Ds := by
    ext1 <;> simp
  rw [e1] at hfwd
  rw [e2] at hbwd
  refine le_antisymm ?_ (Submodule.span_le.2 (fun x hx => hx.1))
  intro t ht
  have hs := hbwd t ht
  rw [hspan] at hs
  have ht_eq : t = (ψ₁ ⊗ₜ[Ω] ψ₂) * ((ψ₁⁻¹ ⊗ₜ[Ω] ψ₂⁻¹) * t) := by
    rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ hψ₁0,
      mul_inv_cancel₀ hψ₂0, ← Algebra.TensorProduct.one_def, one_mul]
  rw [ht_eq]
  generalize (ψ₁⁻¹ ⊗ₜ[Ω] ψ₂⁻¹) * t = s at hs ⊢
  induction hs using Submodule.span_induction with
  | mem x hx =>
    refine Submodule.subset_span ⟨hfwd x hx.1, ?_⟩
    exact tmul_mul_mem_rationalTensors C₁ C₂ L hψ₁L hψ₂L (rationalTensors_mono C₁ C₂ hQ hx.2)
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
  | smul c x _ h1 => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h1

end PadicSections.G.Mv
