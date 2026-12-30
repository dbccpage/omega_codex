import Gln.AutomorphicForms.GeneralLinear.Background.LevelAtFiniteSet

open NumberField IsDedekindDomain Filter RamanujanSelberg
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.SatakeSystemBackground
def AdditiveExponentsAtInfinity (F : Type) [Field F] [NumberField F] : Prop := ∃ p : Form F → (F →+* ℂ) → Multiset ℂ,
  (∀ f g : Form F, (∀ᶠ v in cofinite, ∃ a, Sat v f.φ a ∧ Sat v g.φ a) → p f = p g) ∧
  (∀ S (ε : ℝ) f a l, 0 < ε → Par f S a → Lvl S ε f.φ → (∀ τ, HasInfinitesimalCharacter τ f.φ (l τ)) → p f = l) ∧
  (∀ (c d : Form F) (W : RealIsobaricSum F), (∀ᶠ v in cofinite, ∃ a b, Sat v c.φ a ∧ Sat v d.φ b ∧ W.HasIsobaricSatakeParameters v (ten a b)) →
    ∀ τ, ∑ i, (p (W.f i) τ).map (· + (W.x i : ℂ)) = (p c τ).bind fun z => (p d τ).map (z + ·)) ∧
  (∀ f τ, Eigen f → (p f τ).card = f.n ∧ (p f τ).map (fun z => -conj z) = p f τ) ∧
  (∀ (f : Form F) τ, (∀ᶠ v in cofinite, Sat v f.φ {1}) → p f τ = {0}) ∧
  ∀ (f g : Form F) τ, (∀ᶠ v in cofinite, ∃ a, Sat v f.φ a ∧ Sat v g.φ (a.map (·⁻¹))) → p g τ = (p f τ).map fun z => -z

end GeneralLinearForms.SatakeSystemBackground
