import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.Statement
import Gln.GaussianModel.Varieties.Statement
import Gln.GaussianModel.Varieties.Pascal.Defs
import Gln.GaussianModel.LanglandsGroup.TransferCountabilityGerms
import Gln.GaussianModel.LanglandsGroup.Models.Defs

open Filter GaussianFoundations GaussianFoundations.Integers GaussianVarieties

namespace GeneralLinearForms.Link.V

def St_ground : Prop := ∃ (_ : Ground) (Z : GaussianFoundations.Flow) (N : Cover Setting.Θ Z) (e : Z →ₜ* Setting.G), LanglandsGroupTheory.Equipped Setting.L ∧ LanglandsGroupTheory.IsAbsolute N ∧
  ∀ v, ∀ u ∈ N.act.periods v, Setting.Fixes (.ofAdd (Z.pos u), (e u)⁻¹) v
def IsRep {L : Lin} [World L] {Θ : Theta L} {Z : GaussianFoundations.Flow} (N : Cover Θ Z) (a : ℕ → Multiset ℂ) : Prop := ∃ (m : ℕ) (π : Z →ₜ* Matrix.unitaryGroup (Fin m) ℂ),
  ∀ᶠ p : Nat.Primes in cofinite, ∀ θ, LanglandsGroupTheory.IsFrobenius N p θ → (π θ).val.charpoly.roots = a p
def St_uniq : Prop := ∀ d c S N α N' α', Counts d c S N α → Counts d c S N' α' → ∀ p, N ≤ p → N' ≤ p → p.Prime → ∀ j ≤ 2 * d, α j p = α' j p
def Core : Prop := ∃ (L : Lin) (_ : World L) (_ : Integers.Large L) (Θ : Theta L) (Z : GaussianFoundations.Flow) (N : Cover Θ Z), LanglandsGroupTheory.Equipped L ∧ LanglandsGroupTheory.IsAbsolute N ∧ AllVarieties (IsRep N)

end GeneralLinearForms.Link.V
