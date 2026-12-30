import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.ThetaCrossRatioField

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem fixed_point_add {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}
    {L : IntermediateField K Ω} {X Y : T.M} (hX : T.IsFixedOverSubfield L X) (hY : T.IsFixedOverSubfield L Y) : T.IsFixedOverSubfield L (X + Y) :=
  fun σ hσ => by rw [smul_add, hX σ hσ, hY σ hσ]

theorem pointField_mono {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    {L L' : IntermediateField K Ω} (hLL : L ≤ L') (P : C.CurvePlace₂) : C.ptF L P ≤ C.ptF L' P := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro x (hx | ⟨f, hf, hfP, rfl⟩)
  · exact IntermediateField.subset_adjoin _ _ (Or.inl (hLL hx))
  · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨f, FL_le_FL_of_le₂ C hLL hf, hfP, rfl⟩)

theorem exists_smul_thetaRatio_mem_rationalFunctions (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (hπ : Mor k C T π) (a b b₁ : T.M) (hb : T.IsFixedOverSubfield (k0 K k Ω) b)
    (hb₁ : T.IsFixedOverSubfield (k0 K k Ω) b₁) (φ : C.F)
    (hex : ∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧ T.ϑ (y + b) * T.ϑ (y + (a + b₁)) ≠ 0)
    (hφ : ∀ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b) * T.ϑ (y + (a + b₁)) ≠ 0 →
      φ ∈ V.1 ∧ C.vl V φ = T.ϑ (y + (a + b)) * T.ϑ (y + b₁) / (T.ϑ (y + b) * T.ϑ (y + (a + b₁)))) :
    ∃ c : Ω, c ≠ 0 ∧ c • φ ∈ C.FunctionSubfieldOver (k0 K k Ω ⊔ T.fl a) := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  obtain ⟨x₀, hx₀k, hx₀⟩ := exists_rational_forall_theta_add_ne_zero p K k Ω hp hU C hC h T hT π hπ {a + b₁, b, a + b, b₁}
  have n1 : T.ϑ (x₀ + (a + b₁)) ≠ 0 := by rw [add_comm]; exact hx₀ _ (by simp)
  have n2 : T.ϑ (x₀ + b) ≠ 0 := by rw [add_comm]; exact hx₀ _ (by simp)
  have n3 : T.ϑ (x₀ + (a + b)) ≠ 0 := by rw [add_comm]; exact hx₀ _ (by simp)
  have n4 : T.ϑ (x₀ + b₁) ≠ 0 := by rw [add_comm]; exact hx₀ _ (by simp)
  obtain ⟨L, hL, hFx⟩ := exists_closed_field_fixing_finset hp hU hT {a, b, b₁, x₀}
  have fa : T.IsFixedOverSubfield L a := hFx _ (by simp)
  have fb : T.IsFixedOverSubfield L b := hFx _ (by simp)
  have fb₁ : T.IsFixedOverSubfield L b₁ := hFx _ (by simp)
  have fx : T.IsFixedOverSubfield L x₀ := hFx _ (by simp)
  have hk0L : k0 K k Ω ≤ L := baseFixedField_le_of_closed hU L hL
  have hL₀L : k0 K k Ω ⊔ T.fl a ≤ L := sup_le hk0L (definitionField_le_of_fixed p K k Ω hp hU C hC h T hT π hπ hL fa)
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
  have d1 := left_ne_zero_of_mul hP0
  have d2 := right_ne_zero_of_mul hP0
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
  have hL₀pt : k0 K k Ω ⊔ T.fl a ≤ C.ptF (k0 K k Ω ⊔ T.fl a) P :=
    fun x hx => IntermediateField.subset_adjoin _ _ (Or.inl hx)
  have hk : k0 K k Ω ≤ C.ptF (k0 K k Ω ⊔ T.fl a) P := le_sup_left.trans hL₀pt
  have le_preimage_slice_box : (⨆ j, T.fl (![y₀, x₀, a, b, b₁] j)) ≤ C.ptF (k0 K k Ω ⊔ T.fl a) P := by
    refine iSup_le fun j => ?_
    fin_cases j
    · exact (hπ P y₀ hy).1.trans (pointField_mono C le_sup_left P)
    · exact (PadicSections.G.ValuesInBaseField.fl_le_k0_of_Fx hp hU T hT x₀ hx₀k).trans hk
    · exact le_sup_right.trans hL₀pt
    · exact (PadicSections.G.ValuesInBaseField.fl_le_k0_of_Fx hp hU T hT b hb).trans hk
    · exact (PadicSections.G.ValuesInBaseField.fl_le_k0_of_Fx hp hU T hT b₁ hb₁).trans hk
  have hGpL₀ : C.IsGenericPointOver (k0 K k Ω ⊔ T.fl a) P := ((hGv (k0 K k Ω ⊔ T.fl a)).2 P).1.2
    (fun f hf => ((hGv L).2 P).1.1 hP f (FL_le_FL_of_le₂ C hL₀L hf))
  obtain ⟨f, ⟨hfL₀, hfv⟩, -⟩ := (((hGv _).2 P).2.1 hGpL₀ v (le_preimage_slice_box hvE)).1
  have hfL : f ∈ C.FunctionSubfieldOver L := FL_le_FL_of_le₂ C hL₀L hfL₀
  have hfP : f ∈ P.1 := ((hGv L).2 P).1.1 hP f hfL
  have hcL : algebraMap Ω C.F κ⁻¹ ∈ C.FunctionSubfieldOver L :=
    Subfield.subset_closure (Or.inr ⟨κ⁻¹, L.inv_mem hκL, rfl⟩)
  have hψL : algebraMap Ω C.F κ⁻¹ * f ∈ C.FunctionSubfieldOver L := (C.FunctionSubfieldOver L).mul_mem hcL hfL
  have hu := isUnif_chosenUniformizer C hF P
  have hcf := laurentExpansion_Cf_holds p K k Ω hp hU C hC P (un C P) hu
  have hcP : algebraMap Ω C.F κ⁻¹ ∈ P.1 := P.2.1 κ⁻¹
  have le1 : ∀ g ∈ P.1, P.1.valuation g ≤ P.1.valuation (un C P) ^ (-(0 : ℤ)) := by
    intro g hg; rw [neg_zero, zpow_zero]; exact (P.1.valuation_le_one_iff _).2 hg
  have hm := LeadingCoefficientMul₂.mul_lead C hu hcf.1 hcf.2.1 hcf.2.2.1 (le1 _ hcP) (le1 _ hfP)
  rw [add_zero] at hm
  have hψv : C.vl P (algebraMap Ω C.F κ⁻¹ * f) = T.ThetaTranslateProduct ![a + b, b₁] y₀ / T.ThetaTranslateProduct ![b, a + b₁] y₀ := by
    rw [hcf.2.2.2 _ (P.1.mul_mem _ _ hcP hfP), hm, ← hcf.2.2.2 _ hcP, ← hcf.2.2.2 _ hfP,
      curve_value_const, hfv, dn, dn', hvdef]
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
  refine ⟨κ, hκ0, ?_⟩
  rw [heq, Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hκ0, map_one, one_mul]
  exact hfL₀

end PadicSections.G.Mv
