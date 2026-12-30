import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaTensorBasis.BasisReduction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDescent.TorsionPointField
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.FirstSliceRegular
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.QuotientValue
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace GenericFixedTheta

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {h : ℕ} {T : ThetaVarietyData K Ω}

theorem generic_add_fixed (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) {a z : T.M}
    (ha : T.Gen h (k0 K k Ω) a) (hz : T.IsFixedOverSubfield (k0 K k Ω) z) : T.Gen h (k0 K k Ω) (a + z) :=
  PointFieldGenericSum.gen_add hT (ThetaProductFreezeSecond.fl_le_of_fx_of_Cl hp hU T hT _ (Products₂.c0 p K k Ω hp hU).1 z hz) ha

theorem theta_generic_add_fixed_ne_zero (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) {a z : T.M}
    (ha : T.Gen h (k0 K k Ω) a) (hz : T.IsFixedOverSubfield (k0 K k Ω) z) : T.ϑ (a + z) ≠ 0 :=
  (hT.o6d _ (Products₂.c0 p K k Ω hp hU).1 _ (generic_add_fixed hp hU hT ha hz)).1

theorem fixedPoint_add {L : IntermediateField K Ω} {x y : T.M} (hx : T.IsFixedOverSubfield L x) (hy : T.IsFixedOverSubfield L y) :
    T.IsFixedOverSubfield L (x + y) := fun σ hσ => by rw [smul_add, hx σ hσ, hy σ hσ]

theorem e_ne (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) {C : Cv K Ω} (hC : C.IsCurveModel)
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} {a : T.M} {D : C.Dv} {e : T.M → C.F} {c : C.CurvePlace₂ → T.M → Ωˣ}
    (ha : T.Gen h (k0 K k Ω) a) (hc : Kvc C T π a D e c) {β : T.M} (hβ : T.IsFixedOverSubfield (k0 K k Ω) β)
    (hV : ∃ (V : C.CurvePlace₂) (y : T.M), C.IsRationalPointOver (k0 K k Ω) V ∧ π V = ZarhinThetaJacobians.cl T y ∧ T.IsFixedOverSubfield (k0 K k Ω) y ∧
      T.ϑ (y + β) ≠ 0) : e β ≠ 0 := by
  obtain ⟨V, y, -, hπ, hy, hne⟩ := hV
  have h2 : T.ϑ (y + a + β) ≠ 0 := by
    have := theta_generic_add_fixed_ne_zero hp hU hT ha (fixedPoint_add hy hβ)
    rwa [show a + (y + β) = y + a + β by abel] at this
  exact (ExactOrderValuation.ord_exact p K k Ω hp hU C hC T π a D e c hc V y β hπ hne h2).1

end GenericFixedTheta

end PadicSections.G.Mv
