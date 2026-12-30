import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.InducedAction
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.GradedDistanceBound
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.GradedChainUniqueness

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PP Classical PeriodBoundGradedLattices.Gr
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
namespace GB
theorem _root_.PeriodBoundConeSystems.graded_cones_at_places (hB : BlkGoal) (hC : CutGoal) : LookB := fun {_ _ _ _ _ _} h h₀ S V a =>
  ⟨{ cp := fun ρ => (cpY V ρ _).fil
     copy_lipschitz := fun _ _ _ => LengthPreservingMonotoneMap.lip _
     cp_red := fun _ _ ρ => copy_reduction_comm V ρ
     copy_family := fun _ _ ρ _ => copy_family V ρ h₀
     cp_act := fun _ _ _ ρ => copy_tame_action_comm V ρ
     grade := fun _ _ _ _ _ a₁ a₂ a₃ a₄ a₅ a₆ _ => grade V hC h₀ a₁ a₂ a₃ a₄ a₅ a₆
     twist := fun _ _ _ _ => twist V hB h₀
     Gr_eq := fun ι c z z' p p' f _ hx e k =>
       have q : Par _ fun j (_ : ι.ι j) => z' j := p'.imp fun _ p => p.mono fun _ p _ => p ()
       gr_two V ι c f hx (h.par_mem _ ι _ S.bud q) (a.in_par ι (fun j u => z j u.1) (p.imp fun _ p => p.mono fun _ p u => p u.1))
         ((V.φ ι).const _ (h₀.par_mem _ ι _ S.bud q)) e (a.red_par ι _ q) k }⟩

end GB
end PeriodBoundConeSystems
