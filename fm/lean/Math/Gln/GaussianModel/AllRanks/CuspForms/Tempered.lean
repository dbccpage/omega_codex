import Gln.GaussianModel.AllRanks.CuspForms.Dual
import Gln.GaussianModel.Ramanujan.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Cusp
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] {n : ℕ} {S : Finset (Place E)} {α : Place E → Fin n → ℂ} {f : GA n E → ℂ}

theorem IsForm.tempered (c : IsForm S α f) (ne : f ≠ 0) : ∀ p ∉ S, ∀ i, ‖α p i‖ = 1 := fun p o =>
  RamanujanBound.Main.ramanujan n E p f _ (isCuspForm_iff.2 ⟨ne, c.1⟩) (c.satake p o)

end Grand.Cusp
