import Gln.AutomorphicForms.GeneralLinear.Background.TransferHypotheses

open NumberField IsDedekindDomain Complex RamanujanSelberg
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.SatakeSystemBackground

def LastSph : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (τ : F →+* ℂ) (f : Form F) (l : Multiset ℂ),
  Eigen f → FixedBySpecialOrthogonalAt τ f → HasInfinitesimalCharacter τ f.φ l → (∀ z ∈ l, |z.re| < 1 / 2) ∧ l.map (fun z => -conj z) = l

end GeneralLinearForms.SatakeSystemBackground
