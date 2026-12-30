import Gln.GaussianModel.AllRanks.CuspForms.Whittaker.ColumnExpansion
import Gln.GaussianModel.AllRanks.CuspForms.RapidDecay
import Gln.GaussianModel.AllRanks.CuspForms.Dual

noncomputable section
namespace FormsAsCovers.Boundary
open GaussianFoundations.Ideles RamanujanBound.Cusp RamanujanBound.Change
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

def unipotentSum (w : GA n E → ℂ) (g : GA n E) : ℂ := ∑' y, w (global (upper y) * g)

structure IsWhittaker (a : E) (w : GA n E → ℂ) : Prop where
  continuous : Continuous w
  compact : HasCompactSupport w
  left (y g) : unipotentSum w (upper y * g) = adeleClassCharacter a (simple y) * unipotentSum w g

end FormsAsCovers.Boundary
