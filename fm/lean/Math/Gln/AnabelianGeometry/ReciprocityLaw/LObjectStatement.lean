import Gln.AnabelianGeometry.ReciprocityLaw.Curves
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
open NumberField Filter
open scoped Pointwise PowerSeries

namespace Extension
variable {K : Type} [Field K] [NumberField K] (X : Extension K) {ℓ : ℕ} [Fact ℓ.Prime]

def IsLObject [LinearOrder (Place K)] (φ : Place K → GaloisGroup K)
    (x : K₁ (MvPowerSeries (Place K) (CompletedGroupRing ℓ X.E))) : Prop :=
  IsTransfer (MvPowerSeries.map (CompletedGroupRing.map ℓ X.proj X.continuous))
    (zetaProduct fun v => CompletedGroupRing.of ℓ (φ v)) x

namespace Level
variable {X} (Y : X.Level)

def cusps : Set (Set (Subgroup X.E)) :=
  (fun I => {J | ∃ d ∈ Y.R, d ∈ X.Δ ∧ J = MulAut.conj d • I}) '' X.cuspGroups

def cuspFactor {k : Type} [CommRing k] (r : Y.R) (T : k) : k :=
  ∏ᶠ O ∈ (fun C => Set.range fun i : ℕ => MulAut.conj (r.1 ^ i) • C) '' Y.cusps, (1 - T ^ O.ncard)

variable {Y} (V : Y.Layer ℓ) (ε : GaloisGroup K →ₜ* ℤ_[ℓ]ˣ)

def Layer.zetaFactor (r : Y.R) (T : ℚ_[ℓ]⟦X⟧) : ℚ_[ℓ]⟦X⟧ :=
  let q : ℚ_[ℓ] := (ε (X.proj r)).val
  (V.ρ (Y.proj r)).val.charpolyRev.aeval T * Y.cuspFactor r (q • T) * ((1 - T) * (1 - q • T))⁻¹

def Layer.IsZetaFunction (Z : MvPowerSeries (Place K) ℚ_[ℓ]) : Prop :=
  ∃ z : Place K → ℚ_[ℓ]⟦X⟧, Z = eulerProduct z ∧ (∀ v, (z v).constantCoeff = 1) ∧
    ∀ᶠ v : Place K in cofinite, ∃ r : {w : Place Y.L // w.asIdeal.LiesOver v.asIdeal} → Y.R,
      (∀ w, IsFrobenius w.1 (Y.proj (r w))) ∧
      z v = ∏ᶠ w, V.zetaFactor ε (r w) (.X ^ w.1.asIdeal.inertiaDeg (𝓞 K))

end Level

structure HasLObject (ε : GaloisGroup K →ₜ* ℤ_[ℓ]ˣ) : Prop where
  frobenius : ∀ v : Place K, ∃ σ, IsFrobenius v σ
  existsUnique : ∀ [LinearOrder (Place K)] φ, ∃! x, X.IsLObject (ℓ := ℓ) φ x
  values : ∀ [LinearOrder (Place K)] φ, (∀ v, IsFrobenius v (φ v)) → ∀ x, X.IsLObject φ x →
    ∀ (Y : X.Level) (V : Y.Layer ℓ),
      ∃ Z, HasValue x (CompletedGroupRing.permutation ℓ Y.R) Z ∧ V.IsZetaFunction ε Z
  cyclotomic : X.IsCurve → ∀ σ, ε σ = cyclotomicCharacter _ ℓ σ.toRingEquiv

end Extension

def LObjectTheorem : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.IsHyperbolic →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ ε : GaloisGroup K →ₜ* ℤ_[ℓ]ˣ, X.HasLObject ε

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw
