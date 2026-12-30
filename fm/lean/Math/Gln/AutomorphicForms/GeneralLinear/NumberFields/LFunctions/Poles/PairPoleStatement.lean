import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Statement

open Filter RamanujanSelberg GeneralLinearForms.SatakeSystemBackground
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.Link.LFunctionPoles₂

def PairPole (K : Type) [Field K] [NumberField K] : Prop := ∀ (f g : Form K) (S : Finset (Pl K)) (a b : Pl K → Multiset ℂ), Par f S a → Par g S b →
  ∃ L : ℂ → ℂ, MeromorphicOn L {s | 0 < s.re} ∧ (∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (ten (a v) (b v)) (qs v.1 s))⁻¹) (L s)) ∧
    meromorphicOrderAt L 1 = if ∀ᶠ v in cofinite, b v = (a v).map conj then -1 else 0

end GeneralLinearForms.Link.LFunctionPoles₂
