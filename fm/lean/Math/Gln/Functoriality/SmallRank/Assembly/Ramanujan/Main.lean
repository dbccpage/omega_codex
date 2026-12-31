import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.Main
import Gln.Functoriality.SmallRank.LFunctions.Asai.DichotomyMeans
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.DecompositionClauses
import Gln.Functoriality.SmallRank.LFunctions.Asai.FieldModels
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.ArchimedeanEmbedding
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.SignOfPole
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.CentralCharacter
import Gln.Functoriality.SmallRank.Statements.Ramanujan.OneTemperedPlace
section
namespace CyclicBaseChange
theorem satoTate_and_lifts_gl2_gl3 : (RamAlg ∧ RamSq ∧ Bound ∧ Quarter ∧ OneFin ∧ RamanujanRankLeSix ∧ RamanujanEssentiallySelfDualGL7 ∧ BaseChangeCuspidalPrimeRank) ∧ (RamanujanTemperedOfSquareIntegrableCoefficient ∧ TemperedOfTemperedAtOnePlace ∧ HeckeUEigenvalueBound ∧ RamAlgSol) ∧
    (PrimeIdeal ∧ Trichotomy ∧ SatoTateGL2 ∧ LevelStep ∧ SymmetricCubeLiftGL3 ∧ SatoTateDichotomyGL3) ∧ (SymExact ∧ LiftExact ∧ Exclusive) ∧
    SymmetricSquareAdjointLiftsGL3 ∧ FrobSchur :=
  ⟨⟨ramAlg, ramSq, bound, quarter, oneFin, ramanujanRankLeSix₂, ramanujanEssentiallySelfDualGL7₂, cuspBC⟩, ⟨ramanujanTemperedOfSquareIntegrableCoefficient_holds, temperedOfTemperedAtOnePlace_holds, boundU', ramAlgSol⟩,
    ⟨primeIdealThm, trichotomy, satoTate2, levelStep, sym3GL3, dichotomy3⟩, ⟨symExact, liftExact, exclusiveThm⟩,
    sym2GL3, frobSchur⟩
theorem cuspFormTheorems_first_part : CuspFormTheorems.T1 ∧ CuspFormTheorems.T2 ∧ CuspFormTheorems.T3 ∧ CuspFormTheorems.T5 ∧ CuspFormTheorems.T6 ∧ CuspFormTheorems.T7 ∧ CuspFormTheorems.T8 ∧ CuspFormTheorems.T9 :=
  ⟨restated_ramanujan_algebraic ramAlg, cuspFormTheorem_of_ramanujanL2 ramanujanTemperedOfSquareIntegrableCoefficient_holds, cuspFormTheorem_of_bound bound, restated_ramanujan_le_six_and_essSelfDual_seven ramanujanRankLeSix₂ ramanujanEssentiallySelfDualGL7₂, cuspForm_theorem_six_holds, restated_primeIdeal primeIdealThm, cuspFormTheorem_of_satoTate_of_symExact satoTate2 symExact,
    cuspForm_theorem_nine_of_symmetric_powers sym2GL3 sym3GL3 liftExact⟩
end CyclicBaseChange
end
section
namespace CyclicBaseChange
theorem orthogonalSymplecticDichotomy_holds : OrthogonalSymplecticDichotomy := orthogonalSymplecticDichotomy_of_exteriorSquare extSq
theorem asaiPole_and_exteriorSquare_and_dichotomy : AsaiPole ∧ ExtSq ∧ ExtSqSharp ∧ OrthogonalSymplecticDichotomy := ⟨asaiPole, extSq, extSqSharp, orthogonalSymplecticDichotomy_holds⟩
theorem cuspFormTheorems_second_part : CuspFormTheorems.FormCharacterTheorem ∧ T11' ∧ CuspFormTheorems.QuadraticExtensionOfCMTheorem := ⟨restated_exterior_square extSq, cuspFormTheorem_of_sign_of_tempered orthogonalSymplecticDichotomy_holds tempered_of_temperedAE₃, restated_asai_pole asaiPole⟩
end CyclicBaseChange
end
section
namespace CyclicBaseChange
theorem asaiPoleAll_and_signPole₂ : AsaiPoleAll ∧ SignPole := ⟨asaiPoleAll embAll, signPole orthogonalSymplecticDichotomy_holds frobSchur extSqSharp⟩
end CyclicBaseChange
end
section
namespace CyclicBaseChange
theorem ramanujan_low_rank_twist_and_bounds : RamanujanLowRankSolubleSubfield ∧ RamTwist ∧ BoundEven ∧ BoundInf ∧ InfinitePlaceBoundTowardRamanujan :=
  ⟨ram67Sol, ramTwist fun K _ a π h => temperedAERankSixSeven K a π (.inl h), boundEven, boundInf', boundInf2'⟩
end CyclicBaseChange
end
section
namespace CyclicBaseChange
open V
theorem oneAny_of (o : OneInf) : OneAny := fun F _ _ hF f hE ht => by
  rcases ht with ht | ht
  · exact temperedOfTemperedAtOnePlace_holds F hF f hE ht
  obtain ⟨π, n, s, -⟩ := RamanujanSelberg.dnF F f
  obtain ⟨f', n', s', i'⟩ := RamanujanSelberg.up F π
  have of : RamanujanSelberg.IsVectorOf₂ f π := ⟨n.symm, hE.mono fun v ⟨a, h⟩ => by rw [(s v a h).2]; exact h⟩
  have t : ∃ τ, IsTemperedAtInfinitePlace τ f'.φ := by
    rcases ht with ⟨w, hw, t⟩ | ⟨w, hw, t⟩
    · exact ⟨w.embedding, _, i' _, GlobalToHilbertCoefficient.halfR hw ((l2_converse_at_infinity F π f of).1 w hw t)⟩
    · exact ⟨w.embedding, _, i' _, GlobalToHilbertCoefficient.halfC hw ((l2_converse_at_infinity F π f of).2 w hw t)⟩
  refine tempered_of_temperedAE₃ F hF f (hE.mono fun v ⟨a, h⟩ => ⟨a, h, (o F hF f' t).2.2.2.1 v a ?_⟩)
  obtain ⟨p, e⟩ := s v a h
  rw [← e]; exact s' v p
theorem cusp_form_theorems_all_eleventh_totally_real_or_cm : CuspFormTheorems.T1 ∧ CuspFormTheorems.T2 ∧ CuspFormTheorems.T3 ∧ CuspFormTheorems.T4 ∧ CuspFormTheorems.T5 ∧ CuspFormTheorems.T6 ∧ CuspFormTheorems.T7 ∧ CuspFormTheorems.T8 ∧ CuspFormTheorems.T9 ∧ CuspFormTheorems.FormCharacterTheorem ∧ T11' ∧ CuspFormTheorems.QuadraticExtensionOfCMTheorem :=
  ⟨cuspFormTheorems_first_part.1, cuspFormTheorems_first_part.2.1, cuspFormTheorems_first_part.2.2.1, cuspFormTheorem_four, cuspFormTheorems_first_part.2.2.2.1, cuspFormTheorems_first_part.2.2.2.2.1, cuspFormTheorems_first_part.2.2.2.2.2.1, cuspFormTheorems_first_part.2.2.2.2.2.2.1,
    cuspFormTheorems_first_part.2.2.2.2.2.2.2, cuspFormTheorems_second_part⟩
end CyclicBaseChange
end
section
namespace CyclicBaseChange
theorem oneAny : OneAny := oneAny_of oneInfAll
theorem one_place_and_no_siegel_zero : OneInf ∧ OneAny ∧ NoSiegel ∧ NoSiegelZeroRankLeSix := ⟨oneInfAll, oneAny, noSiegelThm, noSiegel6Thm⟩
theorem noSiegel_and_oneToAll : CuspFormRestatements.NoSiegel ∧ CuspFormRestatements.OneToAll := ⟨restated_noSiegel noSiegelThm, oneToAll_of_oneAny oneAny⟩
end CyclicBaseChange
end
section
namespace CyclicBaseChange
theorem main :
    ((RamAlg ∧ RamSq ∧ Bound ∧ Quarter ∧ OneFin ∧ RamanujanRankLeSix ∧ RamanujanEssentiallySelfDualGL7 ∧ BaseChangeCuspidalPrimeRank) ∧ (RamanujanTemperedOfSquareIntegrableCoefficient ∧ TemperedOfTemperedAtOnePlace ∧ HeckeUEigenvalueBound ∧ RamAlgSol) ∧
      (PrimeIdeal ∧ Trichotomy ∧ SatoTateGL2 ∧ LevelStep ∧ SymmetricCubeLiftGL3 ∧ SatoTateDichotomyGL3) ∧ (SymExact ∧ LiftExact ∧ Exclusive) ∧
      SymmetricSquareAdjointLiftsGL3 ∧ FrobSchur) ∧ (AsaiPole ∧ ExtSq ∧ ExtSqSharp ∧ OrthogonalSymplecticDichotomy) ∧ (AsaiPoleAll ∧ SignPole) ∧
    (RamanujanLowRankSolubleSubfield ∧ RamTwist ∧ BoundEven ∧ BoundInf ∧ InfinitePlaceBoundTowardRamanujan) ∧ (OneInf ∧ OneAny ∧ NoSiegel ∧ NoSiegelZeroRankLeSix) ∧
    CyclicBaseChangeTotallyComplex ∧ QuadraticInductionTotallyComplex :=
  ⟨satoTate_and_lifts_gl2_gl3, asaiPole_and_exteriorSquare_and_dichotomy, asaiPoleAll_and_signPole₂, ramanujan_low_rank_twist_and_bounds, one_place_and_no_siegel_zero, baseChangeC, inductionQ⟩
end CyclicBaseChange
end
