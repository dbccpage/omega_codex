import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.ThetaRatioRational
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.ThetaRatioUniqueness
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.AdditivityInPointMain

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem value_mul_of_regular (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (V : C.CurvePlace₂) {f g : C.F} (hf : f ∈ V.1) (hg : g ∈ V.1) :
    C.vl V (f * g) = C.vl V f * C.vl V g := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hu := isUnif_chosenUniformizer C hC.1 V
  have hcf := laurentExpansion_Cf_holds p K k Ω hp hU C hC V (un C V) hu
  have le1 : ∀ g ∈ V.1, V.1.valuation g ≤ V.1.valuation (un C V) ^ (-(0 : ℤ)) := by
    intro g hg; rw [neg_zero, zpow_zero]; exact (V.1.valuation_le_one_iff _).2 hg
  have hm := LeadingCoefficientMul₂.mul_lead C hu hcf.1 hcf.2.1 hcf.2.2.1 (le1 _ hf) (le1 _ hg)
  rw [add_zero] at hm
  rw [hcf.2.2.2 _ (V.1.mul_mem _ _ hf hg), hm, ← hcf.2.2.2 _ hf, ← hcf.2.2.2 _ hg]

theorem value_eq_mul_theta_ratio (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) {a : T.M} {D : C.Dv}
    {e : T.M → C.F} {c : C.CurvePlace₂ → T.M → Ωˣ} (he : Kvc C T π a D e c) {V : C.CurvePlace₂} (hD : D V = 0)
    {y b : T.M} (hV : π V = ZarhinThetaJacobians.cl T y) (hb : T.ϑ (y + b) ≠ 0) :
    e b ∈ V.1 ∧ C.vl V (e b) = (c V y : Ω) * (T.ϑ (y + a + b) / T.ϑ (y + b)) := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hu := isUnif_chosenUniformizer C hC.1 V
  have hcf := laurentExpansion_Cf_holds p K k Ω hp hU C hC V (un C V) hu
  obtain ⟨h1, h2⟩ := he V y b (un C V) hV rfl hb
  rw [hD, neg_zero, zpow_zero] at h1
  have hm : e b ∈ V.1 := (V.1.valuation_le_one_iff _).1 h1
  refine ⟨hm, ?_⟩
  rw [hcf.2.2.2 _ hm, ← h2, hD]

theorem eq_of_values_eq_on_infinite (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) {S : Set C.CurvePlace₂} (hS : S.Infinite) {f g : C.F}
    (h : ∀ V ∈ S, f ∈ V.1 ∧ g ∈ V.1 ∧ C.vl V f = C.vl V g) : f = g := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  have hdiv := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1
  have hu : ∀ V : C.CurvePlace₂, B.IsUnif V (un C V) := isUnif_chosenUniformizer C hF
  have hcf := fun V : C.CurvePlace₂ => laurentExpansion_Cf_holds p K k Ω hp hU C hC V (un C V) (hu V)
  apply eq_of_infinite_valuation_sub_lt_one C hu hdiv hS
  intro V hV
  obtain ⟨m1, m2, v⟩ := h V hV
  refine valuation_sub_lt_one_of_constCoeff_eq C (hu V) (hcf V).2.1 (hcf V).2.2.1
    ((V.1.valuation_le_one_iff _).2 m2) ((V.1.valuation_le_one_iff _).2 m1) ?_
  rw [← (hcf V).2.2.2 _ m1, ← (hcf V).2.2.2 _ m2, v]

theorem fixed_of_fixed_baseField {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] {T : ThetaVarietyData K Ω} {L : IntermediateField K Ω}
    (hk : k0 K k Ω ≤ L) {X : T.M} (hX : T.IsFixedOverSubfield (k0 K k Ω) X) : T.IsFixedOverSubfield L X :=
  fun σ hσ => hX σ (fun c hc => hσ c (hk hc))

theorem mem_functionsOver_of_theta_ratio (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (hπ : Mor k C T π) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) (a b b₁ : T.M)
    (fa : T.IsFixedOverSubfield L a) (fb : T.IsFixedOverSubfield L b) (fb₁ : T.IsFixedOverSubfield L b₁) (φ : C.F)
    (hex : ∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + b) * T.ϑ (y + (a + b₁)) ≠ 0)
    (hφ : ∀ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b) * T.ϑ (y + (a + b₁)) ≠ 0 →
      φ ∈ V.1 ∧ C.vl V φ = T.ϑ (y + (a + b)) * T.ϑ (y + b₁) / (T.ϑ (y + b) * T.ϑ (y + (a + b₁)))) :
    φ ∈ C.FunctionSubfieldOver L := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  obtain ⟨x₀, hx₀k, hx₀⟩ := exists_rational_forall_theta_add_ne_zero p K k Ω hp hU C hC h T hT π hπ {a + b₁, b, a + b, b₁}
  have n1 : T.ϑ (x₀ + (a + b₁)) ≠ 0 := by rw [add_comm]; exact hx₀ _ (by simp)
  have n2 : T.ϑ (x₀ + b) ≠ 0 := by rw [add_comm]; exact hx₀ _ (by simp)
  have n3 : T.ϑ (x₀ + (a + b)) ≠ 0 := by rw [add_comm]; exact hx₀ _ (by simp)
  have n4 : T.ϑ (x₀ + b₁) ≠ 0 := by rw [add_comm]; exact hx₀ _ (by simp)
  have hk0L : k0 K k Ω ≤ L := baseFixedField_le_of_closed hU L hL
  have fx : T.IsFixedOverSubfield L x₀ := fixed_of_fixed_baseField hk0L hx₀k
  have hGv := genericValuesStatement_holds p K k Ω hp hU C hC
  obtain ⟨P, hP⟩ := (hGv L).1 hL.2
  obtain ⟨y₀, hy₀⟩ := QuotientAddGroup.mk_surjective (π P)
  have hy : π P = ZarhinThetaJacobians.cl T y₀ := hy₀.symm
  have hB : ∀ i, T.IsFixedOverSubfield L (![a + b, b₁] i) := by
    intro i; fin_cases i
    · exact fixed_point_add fa fb
    · exact fb₁
  have hB' : ∀ i, T.IsFixedOverSubfield L (![b, a + b₁] i) := by
    intro i; fin_cases i
    · exact fb
    · exact fixed_point_add fa fb₁
  have hsum : ∑ i, ![a + b, b₁] i = ∑ i, ![b, a + b₁] i := by
    simp [Fin.sum_univ_two]; abel
  have dn : ∀ y : T.M, T.ThetaTranslateProduct ![b, a + b₁] y = T.ϑ (y + b) * T.ϑ (y + (a + b₁)) := by
    intro y; simp [ThetaVarietyData.ThetaTranslateProduct, Fin.prod_univ_two]
  have dn' : ∀ y : T.M, T.ThetaTranslateProduct ![a + b, b₁] y = T.ϑ (y + (a + b)) * T.ϑ (y + b₁) := by
    intro y; simp [ThetaVarietyData.ThetaTranslateProduct, Fin.prod_univ_two]
  have hA : T.IsFixedOverSubfield L (∑ i, ![b, a + b₁] i) := fixed_point_sum hB'
  have hf' : T.ThetaTranslateProduct ![b, a + b₁] ∈ T.Sec L 2 (∑ i, ![b, a + b₁] i) :=
    (Products₂.s0a p K k Ω hp hU h T hT L hL).1 2 _ le_rfl hB'
  have hP0 : T.ThetaTranslateProduct ![b, a + b₁] y₀ ≠ 0 := by
    intro h0
    obtain ⟨V₁, y₁, hV₁, hw₁⟩ := hex
    obtain ⟨z, hz, hz0⟩ := exists_sub_mem_lattice_and_eq_zero hp hU hC hT hπ (placeDivisorEleventhStatement_of jR_holds) jR_holds Products₂.s0b hL hP
      hy le_rfl hA hf' h0 V₁ y₁ hV₁
    apply hw₁
    rw [← dn]
    have e : y₁ = z + (y₁ - z) := by abel
    rw [e]; exact (denominator_add_lattice_eq_zero_iff hT _ z _ hz).2 hz0
  rw [dn] at hP0

  set κ : Ω := T.ϑ (x₀ + (a + b₁)) * T.ϑ (x₀ + b) / (T.ϑ (x₀ + (a + b)) * T.ϑ (x₀ + b₁)) with hκ
  have hκ0 : κ ≠ 0 := div_ne_zero (mul_ne_zero n1 n2) (mul_ne_zero n3 n4)
  have thL : ∀ X, T.IsFixedOverSubfield L X → T.ϑ X ∈ L := fun X hX => (hT.o6a L hL X hX).1
  have hκL : κ ∈ L :=
    L.div_mem (L.mul_mem (thL _ (fixed_point_add fx (fixed_point_add fa fb₁)))
      (thL _ (fixed_point_add fx fb)))
      (L.mul_mem (thL _ (fixed_point_add fx (fixed_point_add fa fb)))
        (thL _ (fixed_point_add fx fb₁)))
  set v : Ω := T.ϑ (y₀ + (a + b)) * T.ϑ (y₀ + b₁) / (T.ϑ (y₀ + b) * T.ϑ (y₀ + (a + b₁))) * κ
    with hvdef
  have hvE : v ∈ ⨆ j, T.fl (![y₀, x₀, a, b, b₁] j) := theta_crossRatio_mem_iSup_pointField hT y₀ x₀ a b b₁
  have hLpt : L ≤ C.ptF L P := fun x hx => IntermediateField.subset_adjoin _ _ (Or.inl hx)
  have le_preimage_slice_box : (⨆ j, T.fl (![y₀, x₀, a, b, b₁] j)) ≤ C.ptF L P := by
    refine iSup_le fun j => ?_
    fin_cases j
    · exact (hπ P y₀ hy).1.trans (pointField_mono C hk0L P)
    · exact (PadicSections.G.ValuesInBaseField.fl_le_k0_of_Fx hp hU T hT x₀ hx₀k).trans (hk0L.trans hLpt)
    · exact (definitionField_le_of_fixed p K k Ω hp hU C hC h T hT π hπ hL fa).trans hLpt
    · exact (definitionField_le_of_fixed p K k Ω hp hU C hC h T hT π hπ hL fb).trans hLpt
    · exact (definitionField_le_of_fixed p K k Ω hp hU C hC h T hT π hπ hL fb₁).trans hLpt
  obtain ⟨f, ⟨hfL, hfv⟩, -⟩ := (((hGv L).2 P).2.1 hP v (le_preimage_slice_box hvE)).1
  have hfP : f ∈ P.1 := ((hGv L).2 P).1.1 hP f hfL
  have hcL : algebraMap Ω C.F κ⁻¹ ∈ C.FunctionSubfieldOver L :=
    Subfield.subset_closure (Or.inr ⟨κ⁻¹, L.inv_mem hκL, rfl⟩)
  have hψL : algebraMap Ω C.F κ⁻¹ * f ∈ C.FunctionSubfieldOver L := (C.FunctionSubfieldOver L).mul_mem hcL hfL
  have hcP : algebraMap Ω C.F κ⁻¹ ∈ P.1 := P.2.1 κ⁻¹
  have hψv : C.vl P (algebraMap Ω C.F κ⁻¹ * f) = T.ThetaTranslateProduct ![a + b, b₁] y₀ / T.ThetaTranslateProduct ![b, a + b₁] y₀ := by
    rw [value_mul_of_regular p K k Ω hp hU C hC P hcP hfP, curve_value_const, hfv, dn, dn', hvdef]
    field_simp
  have hsp := placeValue_eq_ratio_of_generic p K k Ω hp hU C hC h T hT π hπ hL (le_refl 2) _ _ hsum hB hB' hP hy
    (by rw [dn]; exact hP0) _ hψL hψv
  have hψprop : ∀ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y →
      T.ϑ (y + b) * T.ϑ (y + (a + b₁)) ≠ 0 → algebraMap Ω C.F κ⁻¹ * f ∈ V.1 ∧
      C.vl V (algebraMap Ω C.F κ⁻¹ * f) =
        T.ϑ (y + (a + b)) * T.ϑ (y + b₁) / (T.ϑ (y + b) * T.ϑ (y + (a + b₁))) := by
    intro V y hV hd
    obtain ⟨m, hv⟩ := hsp V y hV (by rw [dn]; exact hd)
    exact ⟨m, by rw [hv, dn, dn']⟩
  have heq : φ = algebraMap Ω C.F κ⁻¹ * f :=
    eq_of_placeValue_eq_thetaRatio p K k Ω hp hU C hC h T hT π hπ (a + b) b₁ b (a + b₁) φ _ hex hφ hψprop
  rw [heq]
  exact hψL

end PadicSections.G.Mv
