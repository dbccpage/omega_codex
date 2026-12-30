import Gln.GaussianModel.Arakelov.InfinitePlaces.StabiliserAction
import Gln.GaussianModel.Arakelov.Currents.CycleModels.SubvarietyNeighbourhood

namespace Arakelov.Hodge
open GaussianVarieties GaussianVarieties.Weil Setting Ground Arakelov.Statement
variable [Ground] [Plain]

theorem exists_modelCurrents : ∃ v, IsInfinite v ∧ ∃ (_ : Algebra Qbar ℂ) (C : Currents germs), C.Supports ∧ ∀ h j, IsWeil v h j →
    (∀ z, ∀ t : ℚ, modulus (h z) = t → C.Moves (fun _ => move (acts.symm (h z))) t t fun _ => id) ∧
      C.Moves (fun _ => move (acts.symm j)) 1 (-1) fun _ a => flip a :=
  have ⟨v, i, _, _, _, 𝔓, moves⟩ := Arch.exists_place
  have s : (𝔓.modelCurrents Current.ω_eq_zero).Supports := ⟨fun V _ I _ a => by
    simpa only [show (𝔓.modelCurrents Current.ω_eq_zero).has V = _ from 𝔓.on_eq V] using 𝔓.supports (Z := V.var) (I := I) a⟩
  ⟨v, i, _, _, s, moves s⟩

end Arakelov.Hodge
