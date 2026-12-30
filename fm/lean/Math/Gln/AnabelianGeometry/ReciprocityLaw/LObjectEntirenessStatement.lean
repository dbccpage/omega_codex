import Gln.AnabelianGeometry.ReciprocityLaw.EulerProducts
import Gln.AnabelianGeometry.ReciprocityLaw.LObjectStatement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Extension
open NumberField Filter
open scoped Polynomial PowerSeries

variable {K : Type} [Field K] [NumberField K] {X : Extension K} {p : ℕ} [Fact p.Prime]
  (Y : X.Level) (ε : GaloisGroup K → ℤ_[p]ˣ)
  (x : K₁ (MvPowerSeries (Place K) (CompletedGroupRing p X.E))) (ι : PadicAlgCl p ≃+* ℂ)

def Level.elementaryFactor (r : Y.R) (T : ℚ_[p]⟦X⟧) : ℚ_[p]⟦X⟧ :=
  let q : ℚ_[p] := (ε (X.proj r)).val
  Y.cuspFactor r (q • T) * ((1 - T) * (1 - q • T))⁻¹

def Level.HasNumerator (v : Place K) (P : ℚ_[p][X]) : Prop :=
  ∃ Z, HasValue x (CompletedGroupRing.permutation p Y.R) Z ∧
    ∃ r : {w : Place Y.L // w.asIdeal.LiesOver v.asIdeal} → Y.R,
      (∀ w, IsFrobenius w.1 (Y.proj (r w))) ∧ PowerSeries.mk (fun i => Z.coeff (.single v i)) =
        (P : ℚ_[p]⟦X⟧) * ∏ᶠ w, Y.elementaryFactor ε (r w) (.X ^ w.1.asIdeal.inertiaDeg (𝓞 K))

def Level.HasLFunction (f : ℂ → ℂ) : Prop :=
  ∃ (S : Finset (Place K)) (P : Place K → ℚ_[p][X]) (c : ℝ), (∀ v ∉ S, Y.HasNumerator ε x v (P v)) ∧
    ∀ s : ℂ, c < s.re → HasProd (fun v : {v // v ∉ S} => eulerFactor ι v.1 (P v.1) s) (f s)

variable (X)

def CurveIffEntire : Prop :=
  [X.IsCurve,
    X.IsAdmissible p ∧ ∀ Y : X.Level, ∃ f, Y.HasLFunction ε x ι f ∧ Differentiable ℂ f,
    X.IsAdmissible p ∧ ∀ Y : X.Level, ∃ f, Y.HasLFunction ε x ι f ∧
      AnalyticOnNhd ℂ f (insert 2 {s | 2 < s.re})].TFAE

structure LObjectEntireness : Prop where
  layer : ∀ (Y : X.Level) (V : Y.Layer p), (∀ᶠ w in cofinite, UnramifiedAt V.ρ w) →
    ∀ᶠ v : Place K in cofinite, ∃ Q : {w : Place Y.L // w.asIdeal.LiesOver v.asIdeal} → ℚ_[p][X],
      (∀ w, HasEulerPolynomial V.ρ w.1 (Q w)) ∧ ∀ P, Y.HasNumerator ε x v P ↔
        P = ∏ᶠ w, (Q w).comp (.X ^ w.1.asIdeal.inertiaDeg (𝓞 K))
  criterion : p ≠ 2 → ∀ ι, X.CurveIffEntire ε x ι
  cyclotomic : p ≠ 2 → ∀ ι, X.CurveIffEntire (fun σ => cyclotomicCharacter _ p σ.toRingEquiv) x ι

end Extension

open NumberField in
def LObjectEntirenessCriterion : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
  ∀ (p : ℕ) [Fact p.Prime] (ε : GaloisGroup K →ₜ* ℤ_[p]ˣ), X.HasLObject ε →
  ∀ [LinearOrder (Place K)] φ, (∀ v, IsFrobenius v (φ v)) →
  ∀ x, X.IsLObject φ x → X.LObjectEntireness ε x

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
