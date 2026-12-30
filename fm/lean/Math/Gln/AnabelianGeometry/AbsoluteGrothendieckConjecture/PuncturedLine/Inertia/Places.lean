import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Descent.AutomorphismLifting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.Main

namespace AbsoluteGrothendieck.PuncturedLineGroup.In
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Polynomial
open AbsoluteGrothendieck.LocalLinesDensityOne (IsPlaceOverPoint AtI Ine Geo)
open AbsoluteGrothendieck.GenusZeroProLGluing (Out)
noncomputable section

variable {Ω : Type} [Field Ω] [Algebra ℂ Ω] [Algebra (RatFunc ℂ) Ω] [IsScalarTower ℂ (RatFunc ℂ) Ω]

omit [Algebra (RatFunc ℂ) Ω] [IsScalarTower ℂ (RatFunc ℂ) Ω] in
theorem in_cst {z : Ω} (hz : IsAlgebraic ℂ z) : ∃ c : ℂ, algebraMap ℂ Ω c = z :=
  minpoly.mem_range_of_degree_eq_one ℂ z
    (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hz.isIntegral))

theorem in_geo (γ : Ω ≃ₐ[RatFunc ℂ] Ω) : γ ∈ Geo ℂ Ω := fun z hz => by
  obtain ⟨c, rfl⟩ := in_cst hz
  rw [IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) Ω, γ.commutes]

variable {L : Type} [Field L] [Algebra (RatFunc ℂ) L] [Algebra ℂ L] [IsScalarTower ℂ (RatFunc ℂ) L]
  [Algebra L Ω] [IsScalarTower (RatFunc ℂ) L Ω]

theorem in_cL (c : ℂ) : algebraMap L Ω (algebraMap ℂ L c) = algebraMap ℂ Ω c := by
  rw [IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) L, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]

theorem algebraMap_X_sub_C_tower (c : ℂ) : algebraMap L Ω (algebraMap (RatFunc ℂ) L (algebraMap ℂ[X] (RatFunc ℂ) (X - C c))) =
    algebraMap (RatFunc ℂ) Ω RatFunc.X - algebraMap ℂ Ω c := by
  rw [← IsScalarTower.algebraMap_apply, map_sub, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
    IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) Ω, RatFunc.algebraMap_eq_C]

omit [Algebra ℂ L] [IsScalarTower ℂ (RatFunc ℂ) L] in
theorem algebraMap_X_sub_C_ne_zero (c : ℂ) : algebraMap (RatFunc ℂ) L (algebraMap ℂ[X] (RatFunc ℂ) (X - C c)) ≠ 0 :=
  (_root_.map_ne_zero _).2 (RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero c))

theorem in_lt (O : ValuationSubring Ω) (c : ℂ) :
    (O.comap (algebraMap L Ω)).valuation (algebraMap (RatFunc ℂ) L (algebraMap ℂ[X] (RatFunc ℂ) (X - C c))) < 1 ↔
      algebraMap (RatFunc ℂ) Ω RatFunc.X - algebraMap ℂ Ω c ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff, ← algebraMap_X_sub_C_tower (L := L), valuation_lt_one_iff_inv_not_mem₃ _ (algebraMap_X_sub_C_ne_zero c),
    valuation_lt_one_iff_inv_not_mem₃ _ ((_root_.map_ne_zero _).2 (algebraMap_X_sub_C_ne_zero c)), ValuationSubring.mem_comap, map_inv₀]

variable [Normal (RatFunc ℂ) L]

theorem in_down {O : ValuationSubring Ω} {c : ℂ} {γ : Ω ≃ₐ[RatFunc ℂ] Ω} (hO : IsPlaceOverPoint ℂ O (algebraMap ℂ Ω c))
    (hγ : Ine ℂ O γ) : ∃ V : Place ℂ L, LiesOver V (X - C c) ∧ CurveFundamentalGroupGenerators.Keeps (AlgEquiv.restrictNormalHom L γ) V := by
  have h1 := (in_lt (L := L) O c).2 hO.2.2
  refine ⟨Subtype.mk (O.comap (algebraMap L Ω)) ⟨fun a => ?_, fun h => ?_⟩, h1, fun z => ?_⟩
  · rw [ValuationSubring.mem_comap, in_cL]; exact hO.2.1 a
  · exact (valuation_lt_one_iff_inv_not_mem₃ _ (algebraMap_X_sub_C_ne_zero c)).1 h1 (h ▸ ValuationSubring.mem_top _)
  · show algebraMap L Ω z ∈ O ↔ algebraMap L Ω ((γ.restrictNormal L) z) ∈ O
    rw [AlgEquiv.restrictNormal_commutes]
    exact hγ.2 _

variable [IsAlgClosure (RatFunc ℂ) Ω]

theorem exists_inertia_lift_over_place (V : Place ℂ L) {δ : L ≃ₐ[RatFunc ℂ] L} (h : CurveFundamentalGroupGenerators.Keeps δ V) :
    ∃ (γ : Ω ≃ₐ[RatFunc ℂ] Ω) (O : ValuationSubring Ω), AlgEquiv.restrictNormalHom L γ = δ ∧
      O.comap (algebraMap L Ω) = V.1 ∧ (∀ a : ℂ, algebraMap ℂ Ω a ∈ O) ∧ Ine ℂ O γ := by
  have : IsGalois (RatFunc ℂ) Ω := LocalLinesDensityOne.LineInertia.isGalois_ratFunc_closure
  have : IsGalois L Ω := IsGalois.tower_top_of_isGalois (RatFunc ℂ) L Ω
  obtain ⟨γ, h1, O, h2, h3⟩ := CurveFundamentalGroupGenerators.De.exists_lift_preserving_valuationSubring (Ω := Ω) V.1 δ h
  refine ⟨γ, O, h1, h2, fun a => ?_, in_geo γ, h3⟩
  rw [← in_cL (L := L), ← ValuationSubring.mem_comap, h2]
  exact V.2.1 a

theorem in_up {V : Place ℂ L} {c : ℂ} (hV : LiesOver V (X - C c)) {δ : L ≃ₐ[RatFunc ℂ] L} (h : CurveFundamentalGroupGenerators.Keeps δ V) :
    ∃ γ : Ω ≃ₐ[RatFunc ℂ] Ω, AlgEquiv.restrictNormalHom L γ = δ ∧
      ∃ O : ValuationSubring Ω, IsPlaceOverPoint ℂ O (algebraMap ℂ Ω c) ∧ Ine ℂ O γ := by
  obtain ⟨γ, O, h1, h2, h3, h4⟩ := exists_inertia_lift_over_place (Ω := Ω) V h
  refine ⟨γ, h1, O, ⟨isAlgebraic_algebraMap c, h3, (in_lt (L := L) O c).1 ?_⟩, h4⟩
  rw [h2]
  exact hV

theorem exists_inertia_lift_at_infinity {V : Place ℂ L} (hV : LiesOverInfty V) {δ : L ≃ₐ[RatFunc ℂ] L} (h : CurveFundamentalGroupGenerators.Keeps δ V) :
    ∃ γ : Ω ≃ₐ[RatFunc ℂ] Ω, AlgEquiv.restrictNormalHom L γ = δ ∧
      ∃ O : ValuationSubring Ω, AtI ℂ O ∧ Ine ℂ O γ := by
  obtain ⟨γ, O, h1, h2, h3, h4⟩ := exists_inertia_lift_over_place (Ω := Ω) V h
  refine ⟨γ, h1, O, ⟨h3, fun hx => ?_⟩, h4⟩
  rw [IsScalarTower.algebraMap_apply (RatFunc ℂ) L Ω, ← ValuationSubring.mem_comap, h2,
    ← ValuationSubring.valuation_le_one_iff] at hx
  exact absurd hx (not_le.2 hV)

end
end AbsoluteGrothendieck.PuncturedLineGroup.In
