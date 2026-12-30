import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricInertia.TrivialResidueAction

noncomputable section
namespace PadicSections
namespace G
open B

theorem glGeoA6_sep {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ}
    (W W' : ValuationSubring (M ka K l)) (hne : W ≠ W') :
    ∃ H : Subgroup (Gal ka K l), IsOpenSub H ∧ restrictValuationSubring (FixedFieldInfDelta H) W ≠ restrictValuationSubring (FixedFieldInfDelta H) W' := by
  by_contra h
  push Not at h
  apply hne
  ext a
  obtain ⟨H, hH, ha⟩ := glGeoA5_layer (ka := ka) (K := K) (l := l) a
  exact SetLike.ext_iff.1 (h H hH) ⟨a, ha⟩

theorem glGeoA6_pow_eq_one {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {x : Γ} {n : ℕ}
    (hn : n ≠ 0) (h : x ^ n = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with h1 | h1 | h1
  · exfalso
    have := pow_lt_one₀ zero_le h1 hn
    rw [h] at this; exact lt_irrefl _ this
  · exact h1
  · exfalso
    have := one_lt_pow₀ h1 hn
    rw [h] at this; exact lt_irrefl _ this

end G
end PadicSections

end
