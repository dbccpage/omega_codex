import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.JacquetIntegrals
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.TemperedLifts
import Gln.Functoriality.SmallRank.LFunctions.SplitPlaceEntireness.Main
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements
open NumberField
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange
open SymplecticTransfer UnitaryLift
theorem entire_on_every_line : TEntX := by
  intro k _ _ n κ ψ m σ0 a st τ ℒ hn hU hψ hL σ 𝒲 z hT v hs 𝔉 _ y
  have hS : RankinSelbergTheory.Sha := RankinSelbergTheory.Main.sha
  have hF : UnitaryLift.UnitaryCuspFamilyBoundExists := UnitaryLift.tFam' hS
  obtain ⟨θ, -, hθ⟩ := lift_exp hF exponentBoundOfFamilyBound_holds k n κ ψ m σ0 a st τ ℒ hn hU hψ hL σ 𝒲 z hT v
  obtain ⟨l1, l2⟩ := hL σ 𝒲 z hT
  have ok := tOK k ψ hU v
  refine UnitaryWhittaker.SplitPlaceEntireness.entire_of_mem_entireIntegralFunctions ok hs (iwasawaPropertiesAll_holds k n v _ hn ok) (tMatG k n v _ hn ok 𝔉 _) (hT.2.2.1.1 v) hθ
    (fun Λ h du => ⟨(tFlat k n v _ hn ok 𝔉 ⊥).2 Λ h du, UnitaryLift.sec k n v _ hn ok 𝔉 ⊥ Λ ((tFlat k n v _ hn ok 𝔉 ⊥).2 Λ h) du⟩)
    (l1.split v hs) fun w A hA B hB => ?_
  obtain ⟨θ', -, -, b⟩ := hF k _ (τ σ) w.1 (by omega) l1.unit
  exact JacquetIntegralLines.jp (x := WeilDeligneTheory.ptV k w.1) ⟨ok.cont w, ok.ne w⟩ (by omega) hn (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good _ _)
    (by have := BaseChangeAndInduction.CuspFormLocalComponents₂.loc_gen hS (τ σ) w.1 (by omega); rwa [← hψ] at this) b (𝔉 w) (zc y w) _
    (fun j => l2 w.1 _ j _) hA hB
theorem twist_tempered_of_infinite_places (p : TemperedOfCongruentAtInfinity) : TwistsTempered := JacquetIntegralLines.twist_tempered_of_infinite_place p
theorem tLift3 (p : TemperedOfCongruentAtInfinity) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (sf : TotallyRealFunctoriality.SmallExponentRigidity) : TLift3 := JacquetIntegralLines.tLift3' p S sf RankinSelbergTheory.Main.sha exponentBoundOfFamilyBound_holds
end CyclicBaseChange
