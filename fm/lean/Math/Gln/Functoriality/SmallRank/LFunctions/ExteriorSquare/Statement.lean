import Gln.Functoriality.SmallRank.Statements.Ramanujan.SymmetricExteriorSquareAsai
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
def ExtSqSharp : Prop := ∀ (F : Type) [Field F] [NumberField F] (f χ : Form F) (a : Pl F → Multiset ℂ) (c : Pl F → ℂ), χ.n = 1 →
  (∀ᶠ v in cofinite, Sat v f.φ (a v) ∧ Sat v χ.φ {c v}) → ∀ᶠ S : Finset (Pl F) in atTop, ∃ (g : ℂ → ℂ) (x t : ℝ),
    Differentiable ℂ g ∧ Euler (fun v X => inverseEulerFactor (exteriorSquareProducts (a v)) (c v * X)) S x
      fun s => g s / if Even f.n then s - 1 - t * I else 1
end CyclicBaseChange
