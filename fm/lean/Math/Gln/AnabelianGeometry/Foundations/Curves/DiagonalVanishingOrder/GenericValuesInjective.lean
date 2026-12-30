import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.GenericRegularity
import Gln.AnabelianGeometry.Foundations.Valuations.PlaceExtension.Main

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem eq_zero_of_valuation_algebraMap_lt_one₃ (C : Cv K Ω) (V : C.CurvePlace₂) {c : Ω} (h : V.1.valuation (algebraMap Ω C.F c) < 1) :
    c = 0 := by
  by_contra hc
  rw [Cv.curve_valuation_algebraMap_eq_one V hc] at h
  exact lt_irrefl _ h

theorem value_algebraMap₂ (C : Cv K Ω) (V : C.CurvePlace₂) (c : Ω) : C.vl V (algebraMap Ω C.F c) = c :=
  Cv.placeValue_eq_of_valuation_sub_lt_one (by simp)

theorem valuation_sub_value_lt_one_of_uniformizer (C : Cv K Ω) (hcj : C.HasLaurentCoefficients) (hun : ∀ V : C.CurvePlace₂, ∃ t, B.IsUnif V t) (V : C.CurvePlace₂)
    {f : C.F} (hf : f ∈ V.1) : V.1.valuation (f - algebraMap Ω C.F (C.vl V f)) < 1 := by
  obtain ⟨t, ht⟩ := hun V
  exact Cv.valuation_sub_placeValue_lt_one₅ hcj ht hf

theorem value_add_of_mem (C : Cv K Ω) (hcj : C.HasLaurentCoefficients) (hun : ∀ V : C.CurvePlace₂, ∃ t, B.IsUnif V t) (V : C.CurvePlace₂)
    {f g : C.F} (hf : f ∈ V.1) (hg : g ∈ V.1) : C.vl V (f + g) = C.vl V f + C.vl V g := by
  apply Cv.placeValue_eq_of_valuation_sub_lt_one
  have e : f + g - algebraMap Ω C.F (C.vl V f + C.vl V g) =
      (f - algebraMap Ω C.F (C.vl V f)) + (g - algebraMap Ω C.F (C.vl V g)) := by
    rw [map_add]; ring
  rw [e]
  exact Valuation.map_add_lt _ (valuation_sub_value_lt_one_of_uniformizer C hcj hun V hf) (valuation_sub_value_lt_one_of_uniformizer C hcj hun V hg)

theorem value_neg_of_mem (C : Cv K Ω) (hcj : C.HasLaurentCoefficients) (hun : ∀ V : C.CurvePlace₂, ∃ t, B.IsUnif V t) (V : C.CurvePlace₂)
    {f : C.F} (hf : f ∈ V.1) : C.vl V (-f) = -C.vl V f := by
  apply Cv.placeValue_eq_of_valuation_sub_lt_one
  have e : -f - algebraMap Ω C.F (-C.vl V f) = -(f - algebraMap Ω C.F (C.vl V f)) := by
    rw [map_neg]; ring
  rw [e, Valuation.map_neg]
  exact valuation_sub_value_lt_one_of_uniformizer C hcj hun V hf

theorem value_mul_of_mem (C : Cv K Ω) (hcj : C.HasLaurentCoefficients) (hun : ∀ V : C.CurvePlace₂, ∃ t, B.IsUnif V t) (V : C.CurvePlace₂)
    {f g : C.F} (hf : f ∈ V.1) (hg : g ∈ V.1) : C.vl V (f * g) = C.vl V f * C.vl V g := by
  obtain ⟨t, ht⟩ := hun V
  exact Cv.placeValue_mul hcj ht hf hg

theorem eq_of_value_eq_at_generic_point (C : Cv K Ω) (hcj : C.HasLaurentCoefficients) (hun : ∀ V : C.CurvePlace₂, ∃ t, B.IsUnif V t)
    (L : IntermediateField K Ω) (P : C.CurvePlace₂) (hP : C.IsGenericPointOver L P) {a b : C.F} (ha : a ∈ C.FunctionSubfieldOver L) (hb : b ∈ C.FunctionSubfieldOver L)
    (h : C.vl P a = C.vl P b) : a = b := by
  have haP := mem_place_of_genericPoint C L P hP a ha
  have hbP := mem_place_of_genericPoint C L P hP b hb
  have hd : a - b ∈ C.FunctionSubfieldOver L := sub_mem ha hb
  have hdP : a - b ∈ P.1 := sub_mem haP hbP
  have h0 : C.vl P (a - b) = 0 := by
    rw [sub_eq_add_neg, value_add_of_mem C hcj hun P haP (neg_mem hbP), value_neg_of_mem C hcj hun P hbP, h,
      add_neg_cancel]
  have hs := valuation_sub_value_lt_one_of_uniformizer C hcj hun P hdP
  rw [h0] at hs
  by_cases hc : a - b ∈ algebraMap Ω C.F '' (L : Set Ω)
  · obtain ⟨c, -, hc⟩ := hc
    rw [← hc, map_zero, sub_zero] at hs
    have := eq_zero_of_valuation_algebraMap_lt_one₃ C P hs
    rw [this, map_zero] at hc
    exact sub_eq_zero.1 hc.symm
  · exact absurd ⟨hdP, 0, L.zero_mem, hs⟩ (hP _ hd hc)

end

theorem genericPointSpecializes_holds : GenericPointSpecializes := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT hJ C hC hNH S hΔ hπ hS hO hF x x₀ hx₀ V hP
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hk0 : IsAlgClosed (k0 K k Ω) := by
    have := hU.2.1
    have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
    exact IsAlgClosed.of_ringEquiv k _
      (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K k Ω)).toRingEquiv
  have hcj : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC.1
  have hFF : B.IsFunField Ω C.F := hC.1.1
  have hun : ∀ W : C.CurvePlace₂, ∃ t, B.IsUnif W t := fun W => (PadicSections.V.CBaseT_base Ω C.F hFF).2.1 W
  have hGp : C.IsGenericPointOver (k0 K k Ω) S.P₂ := hS.2.2.2.2.2.1.1
  set L := k0 K k Ω with hLdef
  have hreg : ∀ a ∈ C.FunctionSubfieldOver L, a ∈ S.P₂.1 := fun a ha => mem_place_of_genericPoint C L S.P₂ hGp a ha
  have hinj := fun {a b : C.F} (ha : a ∈ C.FunctionSubfieldOver L) (hb : b ∈ C.FunctionSubfieldOver L) (hab : C.vl S.P₂ a = C.vl S.P₂ b) =>
    eq_of_value_eq_at_generic_point C hcj hun L S.P₂ hGp ha hb hab
  let R : Subring Ω :=
    { carrier := {y | ∃ a, a ∈ C.FunctionSubfieldOver L ∧ a ∈ V.1 ∧ y = C.vl S.P₂ a}
      zero_mem' := ⟨0, zero_mem _, V.1.zero_mem, by
        rw [show (0 : C.F) = algebraMap Ω C.F 0 from (map_zero _).symm, value_algebraMap₂]⟩
      one_mem' := ⟨1, one_mem _, V.1.one_mem, (Cv.placeValue_one₂ _).symm⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, haV, rfl⟩ ⟨b, hb, hbV, rfl⟩
        exact ⟨a + b, add_mem ha hb, V.1.add_mem _ _ haV hbV,
          (value_add_of_mem C hcj hun S.P₂ (hreg a ha) (hreg b hb)).symm⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, haV, rfl⟩ ⟨b, hb, hbV, rfl⟩
        exact ⟨a * b, mul_mem ha hb, V.1.mul_mem _ _ haV hbV,
          (value_mul_of_mem C hcj hun S.P₂ (hreg a ha) (hreg b hb)).symm⟩
      neg_mem' := by
        rintro _ ⟨a, ha, haV, rfl⟩
        exact ⟨-a, neg_mem ha, V.1.neg_mem _ haV, (value_neg_of_mem C hcj hun S.P₂ (hreg a ha)).symm⟩ }
  let rep : R → C.F := fun y => Classical.choose y.2
  have rep_spec : ∀ y : R, rep y ∈ C.FunctionSubfieldOver L ∧ rep y ∈ V.1 ∧ (y : Ω) = C.vl S.P₂ (rep y) :=
    fun y => Classical.choose_spec y.2
  have rep_eq : ∀ (y : R) (a : C.F), a ∈ C.FunctionSubfieldOver L → (y : Ω) = C.vl S.P₂ a → rep y = a := by
    intro y a ha hy
    exact hinj (rep_spec y).1 ha (((rep_spec y).2.2).symm.trans hy)
  let τf : R → Ω := fun y => C.vl V (rep y)
  have τ_eq : ∀ (y : R) (a : C.F), a ∈ C.FunctionSubfieldOver L → (y : Ω) = C.vl S.P₂ a → τf y = C.vl V a := by
    intro y a ha hy; simp only [τf]; rw [rep_eq y a ha hy]
  let τ : R →+* Ω :=
    { toFun := τf
      map_one' := by
        rw [τ_eq 1 1 (one_mem _) (Cv.placeValue_one₂ _).symm, Cv.placeValue_one₂]
      map_mul' := by
        intro y z
        obtain ⟨hy1, hy2, hy3⟩ := rep_spec y
        obtain ⟨hz1, hz2, hz3⟩ := rep_spec z
        rw [τ_eq (y * z) (rep y * rep z) (mul_mem hy1 hz1) (by
          rw [Subring.coe_mul, value_mul_of_mem C hcj hun S.P₂ (hreg _ hy1) (hreg _ hz1), ← hy3, ← hz3]),
          value_mul_of_mem C hcj hun V hy2 hz2]
      map_zero' := by
        rw [τ_eq 0 0 (zero_mem _) (by
          rw [show (0 : C.F) = algebraMap Ω C.F 0 from (map_zero _).symm, value_algebraMap₂]; rfl)]
        rw [show (0 : C.F) = algebraMap Ω C.F 0 from (map_zero _).symm, value_algebraMap₂]
      map_add' := by
        intro y z
        obtain ⟨hy1, hy2, hy3⟩ := rep_spec y
        obtain ⟨hz1, hz2, hz3⟩ := rep_spec z
        rw [τ_eq (y + z) (rep y + rep z) (add_mem hy1 hz1) (by
          rw [Subring.coe_add, value_add_of_mem C hcj hun S.P₂ (hreg _ hy1) (hreg _ hz1), ← hy3, ← hz3]),
          value_add_of_mem C hcj hun V hy2 hz2] }
  have hval : ∀ a : C.F, a ∈ C.FunctionSubfieldOver L → a ∈ V.1 → C.vl V a ∈ L := by
    intro a ha haV
    obtain ⟨c, hc, hlt⟩ := hP.2 a ha haV
    rw [Cv.placeValue_eq_of_valuation_sub_lt_one hlt]; exact hc
  have hτL : ∀ y : R, τ y ∈ L.toSubfield := fun y => hval _ (rep_spec y).1 (rep_spec y).2.1
  obtain ⟨s, hs, -⟩ := ringHomExtendsToSpecialization_holds Ω R L.toSubfield τ hk0 hτL
  have key : ∀ a : C.F, a ∈ C.FunctionSubfieldOver L → a ∈ V.1 → s.SpecializesTo₂ (C.vl S.P₂ a) (C.vl V a) := by
    intro a ha haV
    have := hs ⟨C.vl S.P₂ a, a, ha, haV, rfl⟩
    rwa [show τ ⟨C.vl S.P₂ a, a, ha, haV, rfl⟩ = C.vl V a from τ_eq _ a ha rfl] at this
  refine ⟨s, ?_, key⟩
  intro c hc
  have hcF : algebraMap Ω C.F c ∈ C.FunctionSubfieldOver L := Subfield.subset_closure (Or.inr ⟨c, hc, rfl⟩)
  have := key _ hcF (V.2.1 c)
  rwa [value_algebraMap₂, value_algebraMap₂] at this

end PadicSections.G
