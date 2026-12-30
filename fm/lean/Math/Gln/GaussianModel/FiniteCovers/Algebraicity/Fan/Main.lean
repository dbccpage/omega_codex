import Gln.GaussianModel.FiniteCovers.Algebraicity.Fan.Transfer
import Gln.GaussianModel.FiniteCovers.Algebraicity.Systems.MarkedSystem
import Gln.GaussianModel.FiniteCovers.AmbientClosure
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Main
import Gln.GaussianModel.Foundations.Motives.Averages.Main
import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.Main
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
namespace FiniteCoverTheory.DivisibilityMarkings.Fan
open GaussianFoundations (Lin Sheaves Places PrimeDivisors Constants)
open Entropy (Gauss Model)
open FiniteCoverTheory.Flags Av Systems
open Systems.Frame (generic)
variable {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {C : Constants L} {G : Type} [Finite G]

theorem sits {D : PrimeDivisors L Nat.Primes} {Γ : Gauss C} (K : Cells D G) [Terms L K] {Ω : Type} [Finite Ω] [Nonempty Ω]
    (M : Entropy.Model Γ Ω) : Sits (marked Γ K) D fun y => (member M y) := by
  have val (M : Entropy.Model Γ Ω) (y : (marked Γ K).Flag Ω) : (member M y) = y.map ((generic L).ev M) := rfl
  have smul (s) (y : (marked Γ K).Flag Ω) : (member M ((s : ℝ) • y : GaussianFoundations.Flag _)) = s • (member M y) := by
    rw [val, val]; exact GaussianFoundations.Flag.map_smul ..
  refine ⟨(generic L).dist_member M, smul, fun y => val M y ▸ ((generic L).isEmb_ev M).law _,
    fun y h => neutral_iff_val.1 ((neutral_member M y).2 h), fun γ => ⟨Γ.gate (gateOfPerm M γ), fun y => ?_⟩, fun d h c => ?_⟩
  · rw [member_move, ← gateOfPerm_smul, val, val]
    exact (generic L).map_ev_smul ..
  have m := isMarking_deep (marked Γ K) d c
  have zero : member M (0 : (marked Γ K).Flag Ω) = 0 := (by simpa [dil_nonpos le_rfl] using smul 0 0)
  rw [← average_member M m, average_eq_average (m.map (member M) zero) (fun v n => by rw [deep, dite_eq_right n, zero])
    ⟨h, one_pos, .of_prime fun p => (member M (c p))⟩ fun p => .of_forall fun _ => by rw [deep, dite_eq_left p.2, smul, one_mul]; rfl,
    GaussianFoundations.Flag.one_smul]

theorem hasFans {Z : GaussianFoundations.Flow} (S : Stage L Z) (Γ : Gauss C) (K : Cells S.Θ.primes G) [Terms L K] : HasFans (marked Γ K) :=
  hasFans_of S.T fun _ _ _ => ⟨_, sits K (Classical.arbitrary _)⟩

end FiniteCoverTheory.DivisibilityMarkings.Fan
