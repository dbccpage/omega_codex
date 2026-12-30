import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.ConstantCoefficient

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem automorphyCharacter_map_add {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω)
    (l : T.Λ) (X Y : T.M) : T.χv l (X + Y) = T.χv l X * T.χv l Y := by
  unfold ThetaVarietyData.χv
  rw [map_add, toMul_add, Units.val_mul]

theorem theta_add_lattice₂ {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω)
    (o1 : ∀ X (y : T.Λ), T.ϑ (X + y) = T.c y * T.χv y X * T.ϑ X)
    (l : T.Λ) (X : T.M) : T.ϑ (X + l) = T.c l * T.χv l X * T.ϑ X := o1 X l

theorem thetaPullback_zero_of_const (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (a : T.M) (u : T.M → Ω)
    (c : C.CurvePlace₂ → T.M → Ωˣ)
    (hu : ∀ (V : C.CurvePlace₂) (y b : T.M), π V = ZarhinThetaJacobians.cl T y → T.ϑ (y + b) ≠ 0 →
      u b = (c V y : Ω) * (T.ϑ (y + a + b) / T.ϑ (y + b))) :
    Kvc C T π a 0 (fun b => algebraMap Ω C.F (u b)) c := by
  intro V y b τ hV hτ hθ
  refine ⟨?_, ?_⟩
  · simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero, zpow_zero]
    exact Cv.curve_valuation_const_le_one V _
  · simp only [Finsupp.coe_zero, Pi.zero_apply]
    rw [← hτ, cf_un_zero_algebraMap p K k Ω hp hU C hC V (u b)]
    exact hu V y b hV hθ

end PadicSections.G.Mv
