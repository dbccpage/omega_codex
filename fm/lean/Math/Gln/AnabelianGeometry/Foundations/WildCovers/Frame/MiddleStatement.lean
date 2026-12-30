import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.Frame.CurveStatement
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.KummerPowers
import Gln.AnabelianGeometry.Foundations.WildCovers.WildGroup.PowersAndScaling

open Matrix

namespace PadicSections
namespace Y

open PadicSections.B

def ChartIndependenceCurveData : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F], IsFunField K F →
    GenusGeTwo K F → {V : HPlace K F | V.deg = 1}.Infinite →
  ∃ (p q h d : ℕ) (_ : Fact p.Prime) (_ : Fact q.Prime) (g : S5Geo2 q h d) (zt : Fin d → ℂ_[q]) (ℓ : ℕ)
    (e : Fin h → ℤ_[q]) (x : Fin d → ℂ_[q]), 4 ≤ d ∧
    (∀ I : Finset (Fin d), I.card = 4 → LinearIndependent ℚ_[q] (fun i : I => x i)) ∧
    q ≠ p ∧ p ≠ 2 ∧ q ≠ 2 ∧ (p : ZMod q) = -1 ∧ 0 < g.M0 ∧ (∀ z, ‖g.ps ℓ z‖ = ‖z‖) ∧
    (∀ z ∈ g.K2 e, g.ps ℓ z ∈ g.K2 e) ∧
    (∃ π ∈ g.K2 e, 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ ∀ y ∈ g.K2 e, y ≠ 0 → ∃ k : ℤ, ‖y‖ = ‖π‖ ^ k) ∧
    KummerPrincipalUnitLogarithmOnDisc g ∧ (∀ i, ‖zt i‖ ≤ g.ρ ∧ zt i ∈ g.K2 e) ∧
    (∀ i, x i = ∑ s ∈ Finset.range ((KroneckerSquareCharpoly (g.A ℓ)).natDegree + 1),
      PadicIntToPadicComplex₇ ((KroneckerSquareCharpoly (g.A ℓ)).coeff s) * (g.ps ℓ ^ s) (PadicIntVectorToPadicComplex e ⬝ᵥ L6_ev (g.u i) (zt i))) ∧
    WildCurveConditionsKummerPowers p q h d g zt ℓ e

theorem Lay_curve_of (hPP : PrincipalUnitsPowStable) (hIS : IndependenceStableUnderNatMul) (h : ChartIndependenceCurveData) : CoverWildDataForTateData := by
  intro K F _ _ _ _ hF hg hinf
  obtain ⟨p, q, hh, d, _, _, g, zt, ℓ, e, x, hd, hx, hqp, hp2, hq2, hpq, hM0,
    hψn, hψK, hK2, apply_eq_root_pow_mul, hzt, hxf, hCF⟩ := h K F hF hg hinf
  obtain ⟨m, -, k, _, _, FYk, FY, _, _, _, _, _, act, δ, pts, hY, hT⟩ :=
    wildData_of_wildCurveConditionsKummerPowers hPP hIS p q hh d g zt ℓ e x hd hx hqp hp2 hq2 hpq hM0 hψn
      hψK hK2 apply_eq_root_pow_mul hzt hxf hCF 0
  refine ⟨p, inferInstance, k, inferInstance, inferInstance, FYk, FY, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, act, δ, q, m, pts, hY, ?_⟩
  intro gY φ ρ Dt χ hTa
  obtain ⟨m0, ζ, P, κ, w, hW⟩ := hT gY φ ρ Dt χ hTa
  exact ⟨m0, ζ, P, d, κ, w, hW⟩

theorem Lay_wild_of_mid (h : ChartIndependenceCurveData) : WildCoverExists :=
  Lay_wild (Lay_curve_of principalUnitsPowStable_holds independenceStableUnderNatMul_holds h)

end Y
end PadicSections
