import Gln.Functoriality.SmallRank.Assembly.SolubleTransfers.SolubleRadical
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.BaseChangeFibres
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.ArtinFormalism
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.StableClassOfFields
import Gln.Functoriality.SmallRank.Statements.BaseChange.ArthurClozel
import Gln.Functoriality.SmallRank.LFunctions.EntireConverseTheorem.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.CuspFormFamily
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.ArchimedeanBound
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.ComplexPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.BlockParameter
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.InductionParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.InductionDatum
section
namespace SolubleTowers
open M
theorem baseChange : BaseChange := fun K K' _ _ _ _ _ a =>
  ⟨e1 automorphicTransferInputs_holds I (modelsInAlgClosure_of_towers twF) (plD I) (aIt ac infinitesimalCharArtin_holds twF) (wXa I) bct K K' a, fun g p =>
    ⟨e2 automorphicTransferInputs_holds I (modelsInAlgClosure_of_towers twF) (plD I) ac K K' a g p, fib automorphicTransferInputs_holds I (modelsInAlgClosure_of_towers twF) (plD I) ac K K' a g p⟩⟩
theorem solubleArtinTransfer_theorems_hold : SolubleArtinTransfer.SolubleArtinFiniteHeight ∧ SolubleArtinTransfer.ArtinSolubleConjugationClosure ∧ SolubleArtinTransfer.TensorProductFiniteHeight ∧ SolubleArtinTransfer.CyclicBaseChangeAndInduction := solubleArtinTransfer_of_baseChange_towers_radical baseChange towers radical'
end SolubleTowers
end
section
open NumberField
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.C
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
namespace SolubleTransferFields
theorem baseChange_all_of_admissible {𝒜 : Fld → Prop} (T : AutomorphicTransferInputs) (I : AutomorphicTensorProduct.In) (m : ModelsInAlgClosure) (hP : PlaceDictionary₃) (hA : AIt 𝒜) (hW : WXa) (hB : BCt 𝒜) (hC : ArthurClozel₂ 𝒜)
    (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
    (ha : ∀ (k : Fld) [NumberField k], (k ≃+* K) → 𝒜 k) : CyclicBaseChange.CyclicBaseChangeConclusions K K' := by
  obtain ⟨k, k', _, _, _, s, σ, hle, hi, hc, -, -, hTw, hCy⟩ := m K K'
  have a := ha k s
  refine ⟨fun ht => ?_, fun hG hp => ?_⟩
  · obtain ⟨n, hn⟩ := hTw ht
    have h1 := r1 I hA hW hP hle hi a hn
    have h6 := r6 hB hP hle hi a hn
    obtain ⟨t1, t6⟩ := T.t16 T.tr k k' K K' s σ hc
    have e := (T.e2 T.dn T.up T.isobaricSumRealization₂ T.rkl T.rks K).2.2.2.2.2 K'
    exact ⟨e.1 (t1 h1), e.2 (t6 h6)⟩
  · obtain ⟨t, τ, η, C⟩ := hCy hG hp
    exact ⟨E1.crit T (E1.cuspidalityCriteria_transport s σ hc T.tr (modelE T I hC hP hi a C hp)),
      BaseChangeFibres₂.tr s σ hc T fun p p' r h1 h2 => modelF T I hC hP hi a C hp p p' r h1 h2⟩
theorem cyclicBaseChangeConclusions_of_admissible {𝒜 : Fld → Prop} (U : Up 𝒜) (o : ArthurClozelTotallyComplex 𝒜) (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K']
    [Algebra K K'] (ha : ∀ (k : Fld) [NumberField k], (k ≃+* K) → 𝒜 k) : CyclicBaseChange.CyclicBaseChangeConclusions K K' :=
  have ac := aC U o SolubleTowers.M.qe SolubleTowers.cmp SolubleTowers.twF
  have ia := infCharCompatibility_of_arthurClozel U SolubleTowers.M.I SolubleTowers.M.infO o SolubleTowers.M.qe SolubleTowers.cmp SolubleTowers.twF
  baseChange_all_of_admissible SolubleTowers.M.automorphicTransferInputs_holds SolubleTowers.M.I (SolubleTowers.modelsInAlgClosure_of_towers SolubleTowers.twF) (SolubleTowers.plD SolubleTowers.M.I) (aIt U ac ia SolubleTowers.twF) (SolubleTowers.wXa SolubleTowers.M.I)
    (bCt U SolubleTowers.M.I SolubleTowers.M.nonUnitaryLifts_holds ac ia) ac K K' ha
theorem upAny : Up fun _ => True := fun _ _ _ _ _ => trivial
theorem upC : Up TCx := fun k K h _ t φ r => t _ (r.comp (incl h))
theorem totallyComplex_iff_isTotallyComplex (k : Fld) [NumberField k] : TCx k ↔ IsTotallyComplex k :=
  ⟨fun t => ⟨fun v => InfinitePlace.isComplex_iff.2 (t _)⟩,
    fun _ φ => InfinitePlace.isComplex_mk_iff.1 (IsTotallyComplex.isComplex (InfinitePlace.mk φ))⟩
end SolubleTransferFields
open SolubleTransferFields
theorem acAny (o : ArthurClozelTotallyComplex fun _ => True) : ArthurClozel₂ fun _ => True := aC upAny o SolubleTowers.M.qe SolubleTowers.cmp SolubleTowers.twF
theorem acC (o : ArthurClozelTotallyComplex TCx) : ArthurClozel₂ TCx := aC upC o SolubleTowers.M.qe SolubleTowers.cmp SolubleTowers.twF
theorem endAny (o : ArthurClozelTotallyComplex fun _ => True) : CyclicBaseChange.BaseChangeAny := fun K K' _ _ _ _ _ => cyclicBaseChangeConclusions_of_admissible upAny o K K' fun _ _ _ => trivial
theorem baseChangeTotallyComplex_of_arthurClozel (o : ArthurClozelTotallyComplex TCx) : CyclicBaseChange.CyclicBaseChangeTotallyComplex := fun K K' _ _ tK _ _ _ => cyclicBaseChangeConclusions_of_admissible upC o K K' fun k _ s φ r =>
  InfinitePlace.isComplex_mk_iff.1 (tK.isComplex (InfinitePlace.mk (φ.comp s.symm.toRingHom))) (r.comp _)
end CyclicBaseChange.C
end
end
section
open NumberField
namespace CyclicBaseChange.C
open SolubleTowers.M (O I hx hB infO)
theorem archimedeanBoundAllTwists_holds : ArchimedeanBoundAllTwists := archimedeanBoundAllTwists_of_FamX_TrueX cuspFormFamilyExists_holds archLFactorsWithZeros_holds
theorem converseTheoremEntire_holds : ConverseTheoremEntire := converseTheoremEntire_of_simpleSupercuspidal SimpleTraceFormula.simpleSupercuspidal_types I
theorem aix : AIx := aIx converseTheoremEntire_holds (UnitaryConverseTheorem.SolubleBaseChangeInduction.up' I hx hB O.op4.ac) UnitaryConverseTheorem.SolubleBaseChangeInduction.locO UnitaryConverseTheorem.SolubleBaseChangeInduction.monomial_local_factors UnitaryConverseTheorem.SolubleBaseChangeInduction.irrO
theorem bcx : BCx := bCx I converseTheoremEntire_holds UnitaryConverseTheorem.SolubleBaseChangeInduction.monoB UnitaryConverseTheorem.SolubleBaseChangeInduction.irrB
def TZc : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], IsTotallyComplex k → CriticalStripHolomorphy k
theorem allAutomorphicInduction_of_cyclic (z : TZc) : UnitaryConverseTheorem.SolubleBaseChangeInduction.ForAllComplexCyclicSteps fun _ _ _ _ _ _ _ _ C => UnitaryConverseTheorem.SolubleBaseChangeInduction.AllAutomorphicInduction C.le := by
  intro k k' _ _ d s σ η C hd g
  have t : IsTotallyComplex k' := g.elim (UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.isTotallyComplex_extension₂ C.le) (·.2)
  refine aix k k' d s σ η C hd g ?_ (z k' t)
  rcases g with g | ⟨e, g⟩
  · exact archOcX hx archimedeanBoundAllTwists_holds pQ infO k k' d s σ η C hd g
  · exact archOmX hx archimedeanBoundAllTwists_holds pQ (UnitaryWhittaker.infinitesimalCharacter_baseChange_totallyComplex hx) k k' d s σ η C hd e g
theorem arthur_clozel_induction_baseChange (𝒜 : CharactersWithLocalConditions.Fld → Prop) (z : TZc) (z' : ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], 𝒜 k → CriticalStripHolomorphy k) : ArthurClozelTotallyComplex 𝒜 := by
  intro k k' _ _ d s σ η C hd a g
  have AI := allAutomorphicInduction_of_cyclic z k k' d s σ η C hd g
  have BC : UnitaryConverseTheorem.SolubleBaseChangeInduction.AllUnitaryCuspFormsHaveBaseChange C.le := by
    refine bcx k k' d s σ η C hd g ?_ (z' k a) AI
    rcases g with g | ⟨e, g⟩
    · exact archBcX hx archimedeanBoundAllTwists_holds pQ infO k k' d s σ η C hd g
    · exact archBmX hx archimedeanBoundAllTwists_holds pQ I ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds k k' d s σ η C hd e g
  exact ⟨AI, BC, BaseChangeAndInduction.Main.f33 k k' d s σ η C hd AI BC⟩
theorem converseCyclicSteps_totallyComplex (z : TZc) : ArthurClozelTotallyComplex TCx := arthur_clozel_induction_baseChange _ z fun k _ h => z k ⟨fun w => by
  rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_iff]; exact h _⟩
theorem baseChangeC_of (z : TZc) : CyclicBaseChange.CyclicBaseChangeTotallyComplex := baseChangeTotallyComplex_of_arthurClozel (converseCyclicSteps_totallyComplex z)
theorem baseChangeAny_of (z : ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], CriticalStripHolomorphy k) : CyclicBaseChange.BaseChangeAny :=
  endAny (arthur_clozel_induction_baseChange _ (fun k _ _ => z k) fun k _ _ => z k)
end CyclicBaseChange.C
end
