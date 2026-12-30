import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.LeadingCoefficientProduct
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.ZeroFinitenessStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.ThetaRatioRational
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierGenerators.AutomorphyFactorRational
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MinimalSubspace.SectionValues
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section Kn

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem eq_zero_of_valuation_lt_one_off_finite (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) {f : C.F} (s : Set C.CurvePlace₂) (hs : s.Finite)
    (hf : ∀ V, V ∉ s → V.1.valuation f < 1) : f = 0 := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hbase := PadicSections.V.CBaseT_base Ω C.F hC.1
  have hinf : Infinite C.CurvePlace₂ := hbase.2.2.2.2.1
  by_contra hne
  obtain ⟨D, hD⟩ := hbase.2.2.1 f hne
  have hfin : (s ∪ (D.support : Set C.CurvePlace₂)).Finite := hs.union (Finset.finite_toSet _)
  obtain ⟨V, hV⟩ := hfin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, not_or, Finset.mem_coe, Finsupp.mem_support_iff,
    not_not] at hV
  obtain ⟨t, ht⟩ := hbase.2.1 V
  have h1 := hD V t ht
  rw [hV.2, zpow_zero] at h1
  exact absurd h1 (ne_of_lt (hf V hV.1))

theorem coeff_zero_eq_placeValue (hU : IsUniversalDomain p K k Ω) (hp : p.Prime) {C : Cv K Ω} (hC : C.IsCurveModel) {V : C.CurvePlace₂} {g : C.F}
    (hg : g ∈ V.1) : C.cf V (un C V) 0 g = C.vl V g := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hc := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have ht := isUnif_chosenUniformizer C hC.1 V
  have h1 := Cv.valuation_sub_placeValue_lt_one₅ hc ht hg
  have hv : V.1.valuation g ≤ V.1.valuation (un C V) ^ (-(0 : ℤ)) := by
    rw [neg_zero, zpow_zero]; exact (V.1.valuation_le_one_iff _).2 hg
  have h2 := LeadingCoefficientMul.lead hc ht 0 g hv
  rw [neg_zero, zpow_zero, mul_one, zero_sub, neg_neg, zpow_one] at h2
  have hlt : V.1.valuation (un C V) < 1 := ht.1
  by_contra hne
  have h3 : V.1.valuation (algebraMap Ω C.F (C.cf V (un C V) 0 g - C.vl V g)) = 1 :=
    Cv.curve_valuation_algebraMap_eq_one V (sub_ne_zero.2 hne)
  have h4 : algebraMap Ω C.F (C.cf V (un C V) 0 g - C.vl V g) =
      (g - algebraMap Ω C.F (C.vl V g)) - (g - algebraMap Ω C.F (C.cf V (un C V) 0 g)) := by
    rw [map_sub]; ring
  rw [h4] at h3
  have h5 := Valuation.map_sub V.1.valuation (g - algebraMap Ω C.F (C.vl V g))
    (g - algebraMap Ω C.F (C.cf V (un C V) 0 g))
  rw [h3] at h5
  rcases le_max_iff.1 h5 with h | h
  · exact absurd h (not_le.2 h1)
  · exact absurd (lt_of_le_of_lt h2 hlt) (not_lt.2 h)

theorem eq_mul_of_placeValue_eq_thetaRatio (hU : IsUniversalDomain p K k Ω) (hp : p.Prime) (hZ : ThetaZeroPlacesFinite) {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) {C : Cv K Ω} (hC : C.IsCurveModel) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) {a : T.M}
    {D : C.Dv} {e : T.M → C.F} {c : C.CurvePlace₂ → T.M → Ωˣ} (hK : Kvc C T π a D e c) (y b₁ : T.M) (φ : C.F)
    (hy : ∃ (V : C.CurvePlace₂) (y' : T.M), π V = ZarhinThetaJacobians.cl T y' ∧ T.ϑ (y' + y) ≠ 0)
    (hb₁ : ∃ (V : C.CurvePlace₂) (y' : T.M), π V = ZarhinThetaJacobians.cl T y' ∧ T.ϑ (y' + b₁) ≠ 0)
    (hab : ∃ (V : C.CurvePlace₂) (y' : T.M), π V = ZarhinThetaJacobians.cl T y' ∧ T.ϑ (y' + (a + b₁)) ≠ 0)
    (hφ : ∀ (V : C.CurvePlace₂) (y' : T.M), π V = ZarhinThetaJacobians.cl T y' → T.ϑ (y' + y) * T.ϑ (y' + (a + b₁)) ≠ 0 →
      φ ∈ V.1 ∧ C.vl V φ = T.ϑ (y' + (a + y)) * T.ϑ (y' + b₁) / (T.ϑ (y' + y) * T.ϑ (y' + (a + b₁)))) :
    e y = φ * e b₁ := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hc := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  let Z : T.M → Set C.CurvePlace₂ := fun b => {V | ∃ y' : T.M, π V = ZarhinThetaJacobians.cl T y' ∧ T.ϑ (y' + b) = 0}
  have hZf : ∀ b, (∃ (V : C.CurvePlace₂) (y' : T.M), π V = ZarhinThetaJacobians.cl T y' ∧ T.ϑ (y' + b) ≠ 0) → (Z b).Finite :=
    fun b hb => hZ p K k Ω hp hU C hC h T hT π hπ b hb
  have hfin : (Z y ∪ Z b₁ ∪ Z (a + b₁) ∪ (D.support : Set C.CurvePlace₂)).Finite :=
    (((hZf y hy).union (hZf b₁ hb₁)).union (hZf _ hab)).union (Finset.finite_toSet _)
  suffices hg : e y - φ * e b₁ = 0 from sub_eq_zero.1 hg
  refine eq_zero_of_valuation_lt_one_off_finite hU hC _ hfin fun V hV => ?_
  simp only [Set.mem_union, not_or, Finset.mem_coe, Finsupp.mem_support_iff, not_not] at hV
  obtain ⟨⟨⟨hVy, hVb⟩, hVab⟩, hD⟩ := hV
  obtain ⟨y', hy'⟩ := QuotientAddGroup.mk_surjective (π V)
  have hcl : π V = ZarhinThetaJacobians.cl T y' := hy'.symm
  have n1 : T.ϑ (y' + y) ≠ 0 := fun h0 => hVy ⟨y', hcl, h0⟩
  have n2 : T.ϑ (y' + b₁) ≠ 0 := fun h0 => hVb ⟨y', hcl, h0⟩
  have n3 : T.ϑ (y' + (a + b₁)) ≠ 0 := fun h0 => hVab ⟨y', hcl, h0⟩
  have ht := isUnif_chosenUniformizer C hC.1 V
  obtain ⟨hv1, hc1⟩ := hK V y' y (un C V) hcl rfl n1
  obtain ⟨hv2, hc2⟩ := hK V y' b₁ (un C V) hcl rfl n2
  rw [hD, neg_zero] at hv1 hv2
  rw [hD] at hc1 hc2
  obtain ⟨hφV, hφv⟩ := hφ V y' hcl (mul_ne_zero n1 n3)
  have hφle : V.1.valuation φ ≤ V.1.valuation (un C V) ^ (-(0 : ℤ)) := by
    rw [neg_zero, zpow_zero]; exact (V.1.valuation_le_one_iff _).2 hφV
  have hm := LeadingCoefficientMul.laurentCoeff_mul hc ht 0 0 φ (e b₁) hφle (by rw [neg_zero]; exact hv2)
  rw [add_zero, coeff_zero_eq_placeValue hU hp hC hφV, hc2, hφv] at hm
  have hcg : C.cf V (un C V) 0 (e y - φ * e b₁) = 0 := by
    rw [LaurentCoefficientShift.laurentCoeff_sub₃ hc ht, hc1, hm]
    have e1 : y' + a + y = y' + (a + y) := by abel
    have e2 : y' + a + b₁ = y' + (a + b₁) := by abel
    rw [e1, e2]
    field_simp
    ring
  have hvg : V.1.valuation (e y - φ * e b₁) ≤ V.1.valuation (un C V) ^ (-(0 : ℤ)) := by
    rw [neg_zero, zpow_zero]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rwa [zpow_zero] at hv1
    · rw [map_mul]
      rw [zpow_zero] at hv2
      exact mul_le_one' ((V.1.valuation_le_one_iff _).2 hφV) hv2
  have hl := LeadingCoefficientMul.lead hc ht 0 _ hvg
  rw [hcg, map_zero, zero_mul, sub_zero, zero_sub, neg_neg, zpow_one] at hl
  exact lt_of_le_of_lt hl ht.1

theorem FL_le_of_le {C : Cv K Ω} {L L' : IntermediateField K Ω} (hle : L ≤ L') : C.FunctionSubfieldOver L ≤ C.FunctionSubfieldOver L' :=
  Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono hle))

theorem exists_normalization_mem_functionsOver (hKta : Kta) (hH1 : ThetaRatioIsValue) (hZ : ThetaZeroPlacesFinite) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {C : Cv K Ω} (hC : C.IsCurveModel) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T}
    (hπ : Mor k C T π) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {a : T.M} (ha : T.IsFixedOverSubfield L a) :
    ∃ (D : C.Dv) (e : T.M → C.F) (c : C.CurvePlace₂ → T.M → Ωˣ), Kvc C T π a D e c ∧
      ∀ y, T.IsFixedOverSubfield L y → e y ∈ C.FunctionSubfieldOver L := by
  have : IsAlgClosed Ω := hU.2.2.1
  have hbase := PadicSections.V.CBaseT_base Ω C.F hC.1
  have hinf : Infinite C.CurvePlace₂ := hbase.2.2.2.2.1
  obtain ⟨V₀⟩ : Nonempty C.CurvePlace₂ := inferInstance
  obtain ⟨y₀, hy₀⟩ := QuotientAddGroup.mk_surjective (π V₀)
  have hcl₀ : π V₀ = ZarhinThetaJacobians.cl T y₀ := hy₀.symm
  obtain ⟨A, hA, hAne⟩ := hT.o11 {y₀, y₀ + a} {1} (by
    intro n hn; rw [Finset.mem_singleton] at hn; subst hn
    exact fun hd => hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hd))
  have nA : T.ϑ (y₀ + A) ≠ 0 := by simpa using hAne y₀ (by simp) 1 (by simp)
  have naA : T.ϑ (y₀ + (a + A)) ≠ 0 := by
    have := hAne (y₀ + a) (by simp) 1 (by simp); rw [one_zsmul, add_assoc] at this; exact this
  obtain ⟨D, -, e, ⟨c, hK⟩, hsc⟩ := hKta p K k Ω hp hU C hC h T hT π hπ a
  obtain ⟨s, hs0, hsFL⟩ := hsc A hA
  have hK' := section_family_rescale hp hU hC hK (fun _ => s) (fun _ => hs0) (a₁ := a)
    (c' := fun V y => Units.mk0 s hs0 * c V y) (fun V y b _ _ => by simp [mul_assoc])
  let good : T.M → Prop := fun y => ∃ (V : C.CurvePlace₂) (y' : T.M), π V = ZarhinThetaJacobians.cl T y' ∧ T.ϑ (y' + y) ≠ 0
  refine ⟨D, fun y => if good y then s • e y else 0, fun V y => Units.mk0 s hs0 * c V y, ?_, ?_⟩
  · intro V y' y τ hV hτ hθ
    have hg : good y := ⟨V, y', hV, hθ⟩
    simp only [if_pos hg]
    exact hK' V y' y τ hV hτ hθ
  · intro y hy
    by_cases hg : good y
    · simp only [if_pos hg]
      let Z : T.M → Set C.CurvePlace₂ := fun b => {V | ∃ y' : T.M, π V = ZarhinThetaJacobians.cl T y' ∧ T.ϑ (y' + b) = 0}
      have hZy : (Z y).Finite := hZ p K k Ω hp hU C hC h T hT π hπ y hg
      have hZa : (Z (a + A)).Finite := hZ p K k Ω hp hU C hC h T hT π hπ (a + A) ⟨V₀, y₀, hcl₀, naA⟩
      obtain ⟨V, hV⟩ := (hZy.union hZa).infinite_compl.nonempty
      simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hV
      obtain ⟨y', hy'⟩ := QuotientAddGroup.mk_surjective (π V)
      have hcl : π V = ZarhinThetaJacobians.cl T y' := hy'.symm
      have m1 : T.ϑ (y' + y) ≠ 0 := fun h0 => hV.1 ⟨y', hcl, h0⟩
      have m2 : T.ϑ (y' + (a + A)) ≠ 0 := fun h0 => hV.2 ⟨y', hcl, h0⟩
      obtain ⟨φ, hφ⟩ := hH1 p K k Ω hp hU C hC h T hT π hπ 2 ![a + y, A] ![y, a + A]
        (by simp [Fin.sum_univ_two]; abel) ⟨V, y', hcl, by simp [ThetaVarietyData.ThetaTranslateProduct, Fin.prod_univ_two]; exact ⟨m1, m2⟩⟩
      have hφ' : ∀ (V : C.CurvePlace₂) (y' : T.M), π V = ZarhinThetaJacobians.cl T y' → T.ϑ (y' + y) * T.ϑ (y' + (a + A)) ≠ 0 →
          φ ∈ V.1 ∧ C.vl V φ = T.ϑ (y' + (a + y)) * T.ϑ (y' + A) / (T.ϑ (y' + y) * T.ϑ (y' + (a + A))) := by
        intro V y' hV hne
        have := hφ V y' hV (by simpa [ThetaVarietyData.ThetaTranslateProduct, Fin.prod_univ_two] using hne)
        simpa [ThetaVarietyData.ThetaTranslateProduct, Fin.prod_univ_two] using this
      have hAL : T.IsFixedOverSubfield L A := fx_mono_field (baseField_le_of_closed hU hL) hA
      have hφL : φ ∈ C.FunctionSubfieldOver L := mem_functionsOver_of_theta_ratio p K k Ω hp hU C hC h T hT π hπ hL a y A ha hy hAL φ
        ⟨V, y', hcl, mul_ne_zero m1 m2⟩ hφ'
      have hrat := eq_mul_of_placeValue_eq_thetaRatio hU hp hZ hT hC hπ hK' y A φ hg ⟨V₀, y₀, hcl₀, nA⟩ ⟨V₀, y₀, hcl₀, naA⟩ hφ'
      rw [hrat]
      have hle : k0 K k Ω ⊔ T.fl a ≤ L := sup_le (baseField_le_of_closed hU hL) (PointFieldValueMembership.fieldOfDefinition_le_of_fixed₂ hp hU hT L hL a ha)
      exact Subfield.mul_mem _ hφL (FL_le_of_le hle hsFL)
    · simp only [if_neg hg]
      exact Subfield.zero_mem _

end Kn

end PadicSections.G.Mv
