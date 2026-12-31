import Gln.AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.Statements
import Gln.AnabelianGeometry.Foundations.GroupTheory.MultisetsOfHomomorphisms.InductionStep
import Mathlib

namespace PadicSections.G

open PadicSections.G.FreeT2Main

theorem good_pi_zmod_of_factorial_sq_lt {r n : ℕ} (hr : r.Prime) (hrn : n.factorial ^ 2 < r) (P : Type)
    [Group P] [Fintype P] (d : ℕ) : Good r n P (Fin d → ZMod r) := by
  have : NeZero r := ⟨hr.ne_zero⟩
  induction d with
  | zero => exact base
  | succ d ih =>
    exact transport (Fin.consLinearEquiv (ZMod r) (fun _ : Fin (d + 1) => ZMod r))
      (PadicSections.G.FreeT2Step.step hr hrn ih)

theorem freeT2_holds : PadicSections.G.FreeT2 := by
  intro r n P _ _ A _ _ _ hr hrn O hc hyp
  have : Fact r.Prime := ⟨hr⟩
  have : Module.Finite (ZMod r) A := Module.Finite.of_finite
  exact transport (Module.finBasis (ZMod r) A).equivFun.symm
    (good_pi_zmod_of_factorial_sq_lt hr hrn P _) O hc hyp

end PadicSections.G
