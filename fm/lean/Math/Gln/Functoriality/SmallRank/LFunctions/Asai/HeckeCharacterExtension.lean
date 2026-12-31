import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement02
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.LFunctions.Asai.FiniteAdeles
import Gln.Functoriality.SmallRank.LFunctions.Asai.ClosedSubgroupCharacter
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct

theorem splitStrongMultiplicityOne_of_split (h : SolubleTowers.SplitC) : SplitStrongMultiplicityOne₃ := fun k k' _ _ s σ η C hT a b ua ub H =>
  Multiset.singleton_inj.1 (h k k' 2 s σ η C Nat.prime_two {a} {b}
    (H.mono fun w hw hs => hw (CMBaseChange.tau_ne C _ hs w (BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.2 rfl))))

theorem unramifiedHeckeExtension_of_extension (h : SolubleTowers.IdeleClassUnitaryCharacterExtension) : UnramifiedHeckeExtension := by
  intro k k' _ _ s σ η C hT χ hU
  letI := (incl C.le).toAlgebra
  obtain ⟨E⟩ := CMBaseChange.embEx k k' hT (AutomorphicTensorProduct.finrank_cyc C Nat.prime_two)
  obtain ⟨χ', u, e⟩ := HeckeCharacterExtension.main E χ hU fun H μ a b c d => h k' H μ a b c d
  refine ⟨χ', u, ?_⟩
  filter_upwards [E.ae, CMBaseChange.AsaiHolomorphy.eventually_forall_placesOver (LocalCoefficients.BaseChangeRankOne.unr_ae χ')] with v hv hu
  exact HeckeCharacterExtension.prod_loc_unif_over_eq_loc_unif E e hv hu
end CyclicBaseChange.A
