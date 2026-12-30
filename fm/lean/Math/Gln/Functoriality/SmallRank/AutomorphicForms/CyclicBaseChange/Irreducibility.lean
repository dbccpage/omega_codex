import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement02
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.IrreducibleDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.NonInvariantTypes
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem irrB : BaseChangeLocalIrreducibility := by
  intro k k' _ _ d s σ η C hd A w uA gv
  have gl : Glob := BaseChangeAndInduction.Main.glob
  have he : LocalExponentBounds := BaseChangeAndInduction.Main.exponentBounds_holds
  have P : AutomorphicTensorProduct.Places := AutomorphicTensorProduct.places
  have G := BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good w
  have hw : ∀ a ∈ A, (a.f.loc (und C.le w)).Sph ∨ SplitIn C.le (und C.le w) := fun a ha =>
    gv.elim Or.inr fun h => Or.inl (h a ha)
  have dg : AutomorphicTensorProduct.AllClassesGenericPosDim (ψv w) (DwI C.le A w) := fun c hc => by
    obtain ⟨a, ha, hc'⟩ := Multiset.mem_bind.1 hc
    exact (CyclicBaseChange₃.baseChangeLocalDatum_generic_and_rank gl P C hd a w (hw a ha)).1 c hc'
  refine AutomorphicTensorProduct.irreducible_multiset_of_small_segments G dg fun c hc => ?_
  obtain ⟨a, ha, hc'⟩ := Multiset.mem_bind.1 hc
  have gpc := ((CyclicBaseChange₃.baseChangeLocalDatum_generic_and_rank gl P C hd a w (hw a ha)).1 c hc').2
  by_cases hs : (a.f.loc (und C.le w)).Sph
  · unfold CyclicBaseChange₃.BaseChangeLocalDatum at hc'
    rw [if_pos hs] at hc'
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hc'
    exact TotallyRealFunctoriality.exists_small_unlinkedSegmentProduct (nu_cont z) (fun u => Cv.norm_nu z u) (CyclicBaseChange₃.abs_re_formUnramifiedExponents_lt_half gl he a (uA a ha) _ hs z hz)
  · have hsp := (hw a ha).resolve_left hs
    have hh : ∃ e, IsSplitCompletionIso (incl C.le) (und C.le w) w e := exists_isSplitCompletionIso_of_splitIn P C hd rfl hsp
    unfold CyclicBaseChange₃.BaseChangeLocalDatum at hc' gpc
    rw [if_neg hs, dif_pos hh] at hc'
    rw [Multiset.mem_singleton.1 hc'] at gpc ⊢
    have hT := (splE_incl hh.choose_spec (fd_split P C hd rfl hsp)).symm
    obtain ⟨M, sM, mM⟩ := AutomorphicTensorProduct.unitaryCuspSmallCentres_of_global gl he k a _ (uA a ha)
    obtain ⟨-, -, -, hdm, -⟩ := gl k a.rk a.f (und C.le w) a.2
    exact AutomorphicTensorProduct.exists_small_segments_pull hT G (by rw [hdm]; exact a.2) gpc sM mM
end UnitaryConverseTheorem.SolubleBaseChangeInduction
