import Gln.AutomorphicForms.GeneralLinear.Background.Statement

open NumberField IsDedekindDomain Filter RamanujanSelberg

namespace GeneralLinearForms.SatakeSystemBackground

def HalfIntegralAtInfinity (F : Type) [Field F] [NumberField F] : Prop := ∀ f : Form F, f.IsTemperedAtAlmostAllPlaces → ∀ τ : F →+* ℂ, ∃ (g : Form F) (l : Multiset ℂ),
  (∀ᶠ w in cofinite, ∃ a, Sat w f.φ a ∧ Sat w g.φ a) ∧ HasInfinitesimalCharacter τ g.φ l ∧ ∀ z ∈ l, ∃ m : ℤ, 2 * z.re = m
def HalfIntegralExponents : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F], HalfIntegralAtInfinity F

end GeneralLinearForms.SatakeSystemBackground
