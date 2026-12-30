import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.KummerPairing.RationalNormalization
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.Main
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.GenericValues

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section O

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem section_value_mem_of_rational_point (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) (n : ℕ) (A : T.M) (hn : 2 ≤ n) (hA : T.IsFixedOverSubfield (k0 K k Ω) A)
    (f : T.M → Ω) (hf : f ∈ T.Sec (k0 K k Ω) n A) (a : T.M) (ha : T.IsFixedOverSubfield L a) : f a ∈ L := by
  have hC := baseConstantField_closed_of_universal hU
  have hkL := baseField_le_of_closed hU hL
  obtain ⟨B, hB, hsum, hne⟩ := (Products₂.s0a p K k Ω hp hU h T hT (k0 K k Ω) hC).2.2.2 n A {a} hn hA
  have hne' : T.ThetaTranslateProduct B a ≠ 0 := hne a (Finset.mem_singleton_self a)
  have hq := ((hf B hB hsum).1 a hne').1
  have hq' : f a / T.ThetaTranslateProduct B a ∈ L :=
    (sup_le hkL (PointFieldValueMembership.fieldOfDefinition_le_of_fixed₂ hp hU hT L hL a ha)) hq
  have hD : T.ThetaTranslateProduct B a ∈ L := by
    unfold ThetaVarietyData.ThetaTranslateProduct
    exact prod_mem fun i _ => (hT.o6a L hL (a + B i)
      (PointFieldValueMembership.fixedBy_add₃ L ha (fx_mono_field hkL (hB i)))).1
  have : f a = f a / T.ThetaTranslateProduct B a * T.ThetaTranslateProduct B a := by field_simp
  rw [this]
  exact mul_mem hq' hD

theorem qa_le_of_closed_of_fx (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) (a : T.M) (ha : T.IsFixedOverSubfield L a) : SectionRatioField₂ (k0 K k Ω) T a ≤ L := by
  unfold SectionRatioField₂
  rw [IntermediateField.adjoin_le_iff]
  rintro x (hx | ⟨n, A, f, f', hn, hA, hf, hf', hne, rfl⟩)
  · exact baseField_le_of_closed hU hL hx
  · exact L.div_mem (section_value_mem_of_rational_point hp hU hT hL n A hn hA f hf a ha)
      (section_value_mem_of_rational_point hp hU hT hL n A hn hA f' hf' a ha)

theorem TL_mono_field {C₁ C₂ : Cv K Ω} {L L' : IntermediateField K Ω} (hle : L ≤ L') :
    RationalTensorSubgroup C₁ C₂ L ≤ RationalTensorSubgroup C₁ C₂ L' := by
  unfold RationalTensorSubgroup
  refine AddSubgroup.closure_mono ?_
  rintro _ ⟨f, hf, f', hf', rfl⟩
  exact ⟨f, FL_le_of_le hle hf, f', FL_le_of_le hle hf', rfl⟩

theorem tmul_mul_mem_TL {C₁ C₂ : Cv K Ω} {L : IntermediateField K Ω} {f₁ : C₁.F} {f₂ : C₂.F}
    (h1 : f₁ ∈ C₁.FunctionSubfieldOver L) (h2 : f₂ ∈ C₂.FunctionSubfieldOver L) {t : TensorFunctionField C₁ C₂} (ht : t ∈ RationalTensorSubgroup C₁ C₂ L) :
    (f₁ ⊗ₜ[Ω] f₂) * t ∈ RationalTensorSubgroup C₁ C₂ L := by
  unfold RationalTensorSubgroup at ht ⊢
  induction ht using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, hg, g', hg', rfl⟩ := hx
    refine AddSubgroup.subset_closure ⟨f₁ * g, Subfield.mul_mem _ h1 hg, f₂ * g',
      Subfield.mul_mem _ h2 hg', ?_⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul]
  | zero => rw [mul_zero]; exact AddSubgroup.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact AddSubgroup.add_mem _ hx hy
  | neg x _ hx => rw [mul_neg]; exact AddSubgroup.neg_mem _ hx

theorem kvc_unique_of_theta_ne_zero (hU : IsUniversalDomain p K k Ω) (hp : p.Prime) (hZ : ThetaZeroPlacesFinite) {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) {C : Cv K Ω} (hC : C.IsCurveModel) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) {a : T.M}
    {D : C.Dv} {e e₁ : T.M → C.F} {c : C.CurvePlace₂ → T.M → Ωˣ} (hK : Kvc C T π a D e c)
    (hK₁ : Kvc C T π a D e₁ c) (b : T.M)
    (hb : ∃ (V : C.CurvePlace₂) (y' : T.M), π V = ZarhinThetaJacobians.cl T y' ∧ T.ϑ (y' + b) ≠ 0) : e b = e₁ b := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hc := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hZb := hZ p K k Ω hp hU C hC h T hT π hπ b hb
  suffices hg : e b - e₁ b = 0 from sub_eq_zero.1 hg
  refine eq_zero_of_valuation_lt_one_off_finite hU hC _ (hZb.union (Finset.finite_toSet D.support)) fun V hV => ?_
  simp only [Set.mem_union, not_or, Finset.mem_coe, Finsupp.mem_support_iff, not_not, Set.mem_setOf_eq] at hV
  obtain ⟨hVb, hD⟩ := hV
  obtain ⟨y', hy'⟩ := QuotientAddGroup.mk_surjective (π V)
  have hcl : π V = ZarhinThetaJacobians.cl T y' := hy'.symm
  have n1 : T.ϑ (y' + b) ≠ 0 := fun h0 => hVb ⟨y', hcl, h0⟩
  have ht := isUnif_chosenUniformizer C hC.1 V
  obtain ⟨hv1, hc1⟩ := hK V y' b (un C V) hcl rfl n1
  obtain ⟨hv2, hc2⟩ := hK₁ V y' b (un C V) hcl rfl n1
  rw [hD, neg_zero] at hv1 hv2
  rw [hD] at hc1 hc2
  have hcg : C.cf V (un C V) 0 (e b - e₁ b) = 0 := by
    rw [LaurentCoefficientShift.laurentCoeff_sub₃ hc ht, hc1, hc2, sub_self]
  have hvg : V.1.valuation (e b - e₁ b) ≤ V.1.valuation (un C V) ^ (-(0 : ℤ)) := by
    rw [neg_zero]
    exact (Valuation.map_sub _ _ _).trans (max_le hv1 hv2)
  have hl := LeadingCoefficientMul.lead hc ht 0 _ hvg
  rw [hcg, map_zero, zero_mul, sub_zero, zero_sub, neg_neg, zpow_one] at hl
  exact lt_of_le_of_lt hl ht.1

theorem exists_kvc_sub_principalDivisor (hU : IsUniversalDomain p K k Ω) (hp : p.Prime) {T : ThetaVarietyData K Ω} {C : Cv K Ω} (hC : C.IsCurveModel)
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} {a : T.M} {D : C.Dv} {e : T.M → C.F} {c : C.CurvePlace₂ → T.M → Ωˣ}
    (hK : Kvc C T π a D e c) (f : C.F) (E : C.Dv) (hE : B.IsDivOf Ω C.F f E) :
    ∃ c' : C.CurvePlace₂ → T.M → Ωˣ, Kvc C T π a (D - E) (fun b => f * e b) c' ∧
      ∀ V y, (c' V y : Ω) = C.cf V (un C V) (-E V) f * c V y := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hc := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hfle : ∀ V : C.CurvePlace₂, V.1.valuation f ≤ V.1.valuation (un C V) ^ (-(-E V)) := fun V => by
    rw [neg_neg, hE V _ (isUnif_chosenUniformizer C hC.1 V)]
  have hℓ : ∀ V : C.CurvePlace₂, C.cf V (un C V) (-E V) f ≠ 0 := by
    intro V h0
    have ht := isUnif_chosenUniformizer C hC.1 V
    have hl := LeadingCoefficientMul.lead hc ht (-E V) f (hfle V)
    rw [h0, map_zero, zero_mul, sub_zero] at hl
    have heq := hE V _ ht
    rw [heq] at hl
    have hτ0 : V.1.valuation (un C V) ≠ 0 := by simpa using Cv.ne_zero_of_isUnif₁₀ V ht
    have hτ1 : V.1.valuation (un C V) < 1 := ht.1
    have : V.1.valuation (un C V) ^ (-(-E V - 1)) = V.1.valuation (un C V) ^ (E V) * V.1.valuation (un C V) := by
      rw [show -(-E V - 1) = E V + 1 by ring, zpow_add₀ hτ0, zpow_one]
    rw [this] at hl
    have hpos : 0 < V.1.valuation (un C V) ^ (E V) := by
      rcases (zero_le' : (0 : _) ≤ V.1.valuation (un C V) ^ (E V)).lt_or_eq with h | h
      · exact h
      · exact absurd h.symm (zpow_ne_zero _ hτ0)
    have := mul_lt_of_lt_one_right hpos hτ1
    exact absurd hl (not_le.2 this)
  refine ⟨fun V y => Units.mk0 _ (hℓ V) * c V y, ?_, fun V y => by simp⟩
  intro V y b τ hV hτ hθ
  obtain ⟨hv, hcf⟩ := hK V y b τ hV hτ hθ
  have ht : B.IsUnif V τ := hτ ▸ isUnif_chosenUniformizer C hC.1 V
  have hf' : V.1.valuation f ≤ V.1.valuation τ ^ (-(-E V)) := hτ ▸ hfle V
  refine ⟨?_, ?_⟩
  · have := LeadingCoefficientMul.vle_mul ht hf' hv
    simpa [Finsupp.sub_apply, sub_eq_add_neg, add_comm] using this
  · have hm := LeadingCoefficientMul.laurentCoeff_mul hc ht (-E V) (D V) f (e b) hf' hv
    have hidx : (D - E) V = -E V + D V := by simp [Finsupp.sub_apply]; ring
    dsimp only
    rw [hidx, hm, hcf, ← hτ]
    simp only [Units.val_mul, Units.val_mk0]
    ring

def EvaluationMultiplicativeRegular : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (C₁ C₂ : Cv K Ω) (S : Sf T C₁ C₂) (U : T.M → C₁.Dv × C₂.Dv → Submodule Ω (TensorFunctionField C₁ C₂)), S.IsAdmissible₂ k p →
    Gd p h (k0 K k Ω) S.Δ₁ S.Δ₂ T S.π₁ S.π₂ U → ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L →
    G2 C₁ C₂ L S.P₁ S.P₂ → ∀ (a : T.M) (D : C₁.Dv × C₂.Dv), T.Gen h (k0 K k Ω) a → K2 T S.π₁ S.π₂ a D →
    D.1 S.P₁ = 0 → D.2 S.P₂ = 0 → ∀ t ∈ U a D, ∀ (f₁ : C₁.F) (f₂ : C₂.F), f₁ ∈ S.P₁.1 → f₂ ∈ S.P₂.1 →
      S.ev ((f₁ ⊗ₜ[Ω] f₂) * t) = C₁.vl S.P₁ f₁ * C₂.vl S.P₂ f₂ * S.ev t

theorem exists_ratio_function_value_mul_eq (hKtb : Ktb) (hKte : Kte) (hZ : ThetaZeroPlacesFinite) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {C : Cv K Ω} (hC : C.IsCurveModel) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π)
    {L L₀ : IntermediateField K Ω} (hLL : L ≤ L₀) {P : C.CurvePlace₂} (hP : C.IsGenericPointOver L₀ P) {a : T.M} {D D₁ : C.Dv}
    {e E : T.M → C.F} {c c' : C.CurvePlace₂ → T.M → Ωˣ} (hK : Kvc C T π a D e c)
    (hKE : Kvc C T π a D₁ E c') (b : T.M) (heb : e b ∈ C.FunctionSubfieldOver L) (hEb : E b ∈ C.FunctionSubfieldOver L)
    (hnz : ∀ y, π P = ZarhinThetaJacobians.cl T y → T.ϑ (y + b) ≠ 0 ∧ T.ϑ (y + a + b) ≠ 0) :
    ∃ φ : C.F, φ ∈ C.FunctionSubfieldOver L ∧ φ ≠ 0 ∧ B.IsDivOf Ω C.F φ (D - D₁) ∧ φ ∈ P.1 ∧
      ∀ y, π P = ZarhinThetaJacobians.cl T y → C.vl P φ * (c P y : Ω) = (c' P y : Ω) := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hc := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  obtain ⟨y₀, hy₀⟩ := QuotientAddGroup.mk_surjective (π P)
  have hcl₀ : π P = ZarhinThetaJacobians.cl T y₀ := hy₀.symm
  obtain ⟨f, hf0, hf⟩ := ((hKtb p K k Ω hp hU C hC h T hT π hπ a D ⟨e, c, hK⟩).2 D₁).1 ⟨E, c', hKE⟩
  obtain ⟨ct, hKt, hct⟩ := exists_kvc_sub_principalDivisor hU hp hC hK f _ hf
  rw [sub_sub_cancel] at hKt
  obtain ⟨κ, hκ⟩ := hKte p K k Ω hp hU C hC h T hT π hπ a D₁ E (fun b => f * e b) c' ct hKE hKt
  have hKs := section_family_rescale hp hU hC hKt (fun _ => ((κ⁻¹ : Ωˣ) : Ω)) (fun _ => Units.ne_zero _) (a₁ := a)
    (c' := c') (fun V y b hV _ => by
      rw [hκ V y hV]
      have hk : ((κ⁻¹ : Ωˣ) : Ω) * (κ : Ω) = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      simp only [Units.val_mul]
      linear_combination ((c' V y : Ω) * (T.ϑ (y + a + b) / T.ϑ (y + b))) * hk)
  have hb₀ : ∃ (V : C.CurvePlace₂) (y' : T.M), π V = ZarhinThetaJacobians.cl T y' ∧ T.ϑ (y' + b) ≠ 0 := ⟨P, y₀, hcl₀, (hnz y₀ hcl₀).1⟩
  have hEq := kvc_unique_of_theta_ne_zero hU hp hZ hT hC hπ hKE hKs b hb₀
  set φ : C.F := algebraMap Ω C.F ((κ⁻¹ : Ωˣ) : Ω) * f with hφdef
  have hEq' : E b = φ * e b := by rw [hEq]; simp only [Algebra.smul_def, hφdef]; ring
  have ht := isUnif_chosenUniformizer C hC.1 P
  obtain ⟨-, hcf⟩ := hK P y₀ b (un C P) hcl₀ rfl (hnz y₀ hcl₀).1
  have heb0 : e b ≠ 0 := by
    intro h0
    rw [h0, LaurentCoefficientShift.laurentCoeff_zero₂ hc ht] at hcf
    have := (hnz y₀ hcl₀)
    exact mul_ne_zero (Units.ne_zero _) (div_ne_zero this.2 this.1) hcf.symm
  have hφL : φ ∈ C.FunctionSubfieldOver L := by
    have : φ = E b / e b := by rw [hEq']; field_simp
    rw [this]; exact Subfield.div_mem _ hEb heb
  have hφ0 : φ ≠ 0 := mul_ne_zero (by simpa using Units.ne_zero (κ⁻¹)) hf0
  have hdivφ : B.IsDivOf Ω C.F φ (D - D₁) := fun V t ht' => by
    rw [hφdef, map_mul, Cv.curve_valuation_algebraMap_eq_one V (Units.ne_zero _), one_mul]; exact hf V t ht'
  have hLFL : ∀ g, g ∈ C.FunctionSubfieldOver L → g ∈ C.FunctionSubfieldOver L₀ := fun g hg => FL_le_of_le hLL hg
  have hD0 : D P = 0 := divisor_apply_eq_zero_of_theta_ne_zero p K k Ω hp hU C hC T π hP hK hcl₀ (hnz y₀ hcl₀).1 (hnz y₀ hcl₀).2 (hLFL _ heb)
  have hD10 : D₁ P = 0 := divisor_apply_eq_zero_of_theta_ne_zero p K k Ω hp hU C hC T π hP hKE hcl₀ (hnz y₀ hcl₀).1 (hnz y₀ hcl₀).2
    (hLFL _ hEb)
  have hEP : (D - D₁) P = 0 := by simp [Finsupp.sub_apply, hD0, hD10]
  have hφP : φ ∈ P.1 := by
    have := hdivφ P _ ht
    rw [hEP, zpow_zero] at this
    exact (P.1.valuation_le_one_iff _).1 this.le
  refine ⟨φ, hφL, hφ0, hdivφ, hφP, fun y hy => ?_⟩
  rw [← coeff_zero_eq_placeValue hU hp hC hφP, hφdef, LaurentCoefficientShift.laurentCoeff_smul₂ hc ht]
  have h1 := hct P y
  have h2 := congrArg Units.val (hκ P y hy)
  rw [Units.val_mul] at h2
  rw [hEP, neg_zero] at h1
  rw [h1] at h2
  rw [mul_assoc, h2]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp

theorem normalizedIsStrongNormalForm_of_premises (hKta : Kta) (hKtb : Ktb) (hKte : Kte) (hH1 : ThetaRatioIsValue) (hZ : ThetaZeroPlacesFinite)
    (hK1 : TelescopedSectionsRational) (hPp : MultiplicationByIntegerProperty) (hEv : EvaluationMultiplicativeRegular) : NormalizedIsStrongNormalForm := by
  intro p K k Ω _ _ _ _ _ _ _ hp hum h T hT C₁ C₂ S U hS hGd h8 n hn L a' Ψ hN
  obtain ⟨hCl, hG2, D, e₁, e₂, c₁, c₂, B, t, b, b', hgen, hfa, hKa1, hKa2, he, ht, htQ, hb, hb', he1b,
    he2b', hnz1, hnz2, hB, hsum, hform⟩ := hN
  obtain ⟨D₁', e₁', c₁', hK1', he1'⟩ := exists_normalization_mem_functionsOver hKta hH1 hZ hp hum hT hS.1 hS.2.2.1 hCl hfa
  obtain ⟨D₂', e₂', c₂', hK2', he2'⟩ := exists_normalization_mem_functionsOver hKta hH1 hZ hp hum hT hS.2.1 hS.2.2.2.1 hCl hfa
  obtain ⟨E₁, E₂, hKE1, hKE2, hEL⟩ := hK1 p K k Ω hp hum h T hT C₁ C₂ S U hS hGd L hCl hG2 a' (D₁', D₂')
    e₁' e₂' c₁' c₂' hgen hfa hK1' hK2' (fun y hy => ⟨he1' y hy, he2' y hy⟩)
  have hkL := baseField_le_of_closed hum hCl
  have hbL : T.IsFixedOverSubfield L b := fx_mono_field hkL hb
  have hb'L : T.IsFixedOverSubfield L b' := fx_mono_field hkL hb'
  have hL₀ : L ≤ C₂.ptF L S.P₂ := fun x hx => IntermediateField.subset_adjoin K _ (Or.inl hx)
  obtain ⟨φ₁, hφ₁L, hφ₁0, hφ₁d, hφ₁P, hφ₁v⟩ := exists_ratio_function_value_mul_eq hKtb hKte hZ hp hum hT hS.1 hS.2.2.1 hL₀
    hG2.2 hKa1 hKE1 b (he b hbL).1 (hEL b hbL).1 (fun y hy => hnz1 y hy.symm)
  obtain ⟨φ₂, hφ₂L, hφ₂0, hφ₂d, hφ₂P, hφ₂v⟩ := exists_ratio_function_value_mul_eq hKtb hKte hZ hp hum hT hS.2.1 hS.2.2.2.1 le_rfl
    hG2.1 hKa2 hKE2 b' (he b' hb'L).2 (hEL b' hb'L).2 (fun y hy => hnz2 y hy.symm)
  have hgenA : T.Gen h (k0 K k Ω) (p • a') := PadicSections.G.DegreeGenericProof.degreeGenericPoint_of hPp p K k Ω hp hum h T hT a' hgen
  have hK2a : K2 T S.π₁ S.π₂ (p • a') D := ⟨⟨e₁, c₁, hKa1⟩, ⟨e₂, c₂, hKa2⟩⟩
  let E : C₁.Dv × C₂.Dv := (D.1 - p • D₁', D.2 - p • D₂')
  have ht' : (φ₁ ⊗ₜ[Ω] φ₂) * t ∈ U (p • a') (p • (D₁', D₂')) := by
    have := (hGd.1 (p • a') D hgenA hK2a).2.2.1 φ₁ φ₂ E hφ₁0 hφ₂0 hφ₁d hφ₂d t ht
    have hDE : D - E = p • (D₁', D₂') := by
      ext <;> simp [E, Prod.smul_fst, Prod.smul_snd]
    rwa [hDE] at this
  have hfaA : T.IsFixedOverSubfield L (p • a') := fx_nsmul_point hfa p
  have htL : t ∈ RationalTensorSubgroup C₁ C₂ L := TL_mono_field (qa_le_of_closed_of_fx hp hum hT hCl _ hfaA) htQ
  obtain ⟨y₀, hy₀⟩ := QuotientAddGroup.mk_surjective (S.π₁ S.P₁)
  have hD1 : D.1 S.P₁ = 0 := divisor_apply_eq_zero_of_theta_ne_zero p K k Ω hp hum C₁ hS.1 T S.π₁ hG2.2 hKa1 hy₀.symm (hnz1 y₀ hy₀).1
    (hnz1 y₀ hy₀).2 (FL_le_of_le hL₀ (he b hbL).1)
  obtain ⟨y₀', hy₀'⟩ := QuotientAddGroup.mk_surjective (S.π₂ S.P₂)
  have hD2 : D.2 S.P₂ = 0 := divisor_apply_eq_zero_of_theta_ne_zero p K k Ω hp hum C₂ hS.2.1 T S.π₂ hG2.1 hKa2 hy₀'.symm
    (hnz2 y₀' hy₀').1 (hnz2 y₀' hy₀').2 (he b' hb'L).2
  have hev := hEv p K k Ω hp hum h T hT C₁ C₂ S U hS hGd L hCl hG2 (p • a') D hgenA hK2a hD1 hD2 t ht
    φ₁ φ₂ hφ₁P hφ₂P
  refine ⟨hCl, hG2, p • a', a', D, (D₁', D₂'), e₁, e₁', e₂, e₂', c₁, c₁', c₂, c₂', 1, B, t, (φ₁ ⊗ₜ[Ω] φ₂) * t,
    b, b', rfl, hgen, hfa, hKa1, hKa2, hK1', hK2', fun y hy => ⟨(he y hy).1, (he y hy).2, he1' y hy, he2' y hy⟩,
    ht, htQ, ht', tmul_mul_mem_TL hφ₁L hφ₂L htL, L.one_mem, one_ne_zero, ?_, hb, hb', he1b, he2b', hnz1, hnz2,
    hB, hsum, hform⟩
  intro y₁ y₂ hy₁ hy₂
  rw [hev]
  have v1 := hφ₁v y₁ hy₁.symm
  have v2 := hφ₂v y₂ hy₂.symm
  have n1 : (c₁ S.P₁ y₁ : Ω) ≠ 0 := Units.ne_zero _
  have n2 : (c₂ S.P₂ y₂ : Ω) ≠ 0 := Units.ne_zero _
  have n3 : (c₁' S.P₁ y₁ : Ω) ≠ 0 := Units.ne_zero _
  have n4 : (c₂' S.P₂ y₂ : Ω) ≠ 0 := Units.ne_zero _
  have hv1 : C₁.vl S.P₁ φ₁ = (c₁' S.P₁ y₁ : Ω) ^ p / (c₁ S.P₁ y₁ : Ω) := by
    rw [eq_div_iff n1, v1]; simp
  have hv2 : C₂.vl S.P₂ φ₂ = (c₂' S.P₂ y₂ : Ω) ^ p / (c₂ S.P₂ y₂ : Ω) := by
    rw [eq_div_iff n2, v2]; simp
  rw [hv1, hv2]
  field_simp
  ring

end O

end PadicSections.G.Mv
