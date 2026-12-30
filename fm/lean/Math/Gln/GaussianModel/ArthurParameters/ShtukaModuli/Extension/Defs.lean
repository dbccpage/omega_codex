import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Defs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  {w : List C.Node} {𝔖 : Setup G 𝔊 w}
open RamanujanBound Variety

abbrev _root_.RamanujanBound.Variety.Covering.shrink {k Γ : Type} [CommRing k] [Group Γ] {X : Variety k} (C : X.Covering Γ) (I : Ideal X.A) [X.Homog I]
    (le : C.I ≤ I) : X.Covering Γ := ⟨I, C.move, fun h => C.move_mul (le.trans h)⟩

open Classical in
def Path.moving (z : Path 𝔊.k 𝔖) : Finset (Fin w.length) := {j | z.moves j ≠ 0}

@[simp] theorem Path.mem_moving {z : Path 𝔊.k 𝔖} {j} : j ∈ z.moving ↔ z.moves j ≠ 0 := by simp [moving]

namespace Embedding.Moduli
variable {E : Embedding 𝔖} (M : E.Moduli)

def I₂ : Ideal M.X.A := M.X.vanishing ((fun z => (M.germ z).pt) '' {z | z.moving.card ≤ 2})

instance : M.X.Homog M.I₂ := inferInstanceAs (M.X.Homog (M.X.vanishing _))

theorem mem_I₂ {a} : a ∈ M.I₂ ↔ ∀ z : Path 𝔊.k 𝔖, z.moving.card ≤ 2 → a ∈ (M.germ z).pt.ideal := by simp [I₂]

theorem I_le : M.I ≤ M.I₂ := Variety.le_of_forms fun s h => M.mem_I₂.2 fun z _ => (M.mem_I s).1 h z

abbrev cover₂ : M.X.Covering 𝔖.Γ := M.cover.shrink M.I₂ (M.cover_I ▸ M.I_le)

end Embedding.Moduli
end ArthurParameters.Carrier
