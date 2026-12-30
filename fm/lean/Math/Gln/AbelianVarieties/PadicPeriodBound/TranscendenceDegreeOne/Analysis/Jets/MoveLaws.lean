import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.AdditionLaw.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.FlatFrames.LowerBound
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.FlatFrames.Main

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open Cx
theorem basicLawsStatement_holds : BasicLawsStatement := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ c _ _ _ q h v I e s M T L =>
  have hC : 2 * c.h ≤ c.C := q ▸ h
  { ex := ex_at hC I T L
    see := At.sees hC I T L
    con := carrier_of_mem_of_forall_index hC I T L
    cen := fun _ u => have b := bijOn_family_low_of_unimodular hC I T u.1; ⟨b.1, b.2.1, b.2.2, fun α => α.cen hC I T L u, central_action_intertwines_move u.1⟩
    ren := At.see_rename_comm hC I T L
    hat := fun _ _ o d₀ d₄ => have a := move_bijOn_and_commute I T o d₀ d₄
      ⟨a.1, fun f m => have b := a.2 f m; ⟨b.1, b.2.1, b.2.2.1, b.2.2.2, fun _ _ h α _ F =>
        lower (jets hC) (flats (jets hC)) I T L o d₀ d₄ a.1 m h α F (b.2.1.1 F)⟩⟩
    add := addition_law_for_moves I T
    up := fun _ _ _ _ _ T' l u => ⟨carrier_of_thin_of_le hC I T T' l u, fun _ _ o d₀ d₄ => centralMaps_of_thin_of_le I T o d₀ d₄ T' l u⟩ }

end TranscendenceDegreeOne.E
