import Gln.Functoriality.AllFields.Statement
import Gln.Functoriality.AllFields.Frame
import Gln.Functoriality.AllFields.StrongArtin
import Gln.Functoriality.AllFields.ExactLifts
import Gln.Functoriality.AllFields.ArtinLFunction
import Gln.Functoriality.AllFields.TensorProducts
import Gln.Functoriality.AllFields.TemperedRankTwo
import Gln.Functoriality.AllFields.RankAtMostSix
import Gln.Functoriality.AdmissibleClasses.MainClauses.Main
import Gln.Functoriality.AllFields.CyclicSteps
import Gln.Functoriality.AllFields.SatoTate
open NumberField
set_option linter.unusedVariables false
noncomputable section
namespace FunctorialityAllFields
open AutomorphicRepresentation AutomorphicRepresentation.TransfersOverAllFields FunctorialityAllFields.NumberFieldFrame
theorem three (i : Ind) (b : UnitaryWeakBaseChange) : Three :=
  have t := trAll SolubleTowers.M.I SolubleTowers.M.Z i b
  ⟨fun K _ P hP => spanAll SolubleTowers.M.I i K P hP, t, f4 t⟩
theorem indF_of_ind (i : Ind) (k : CharactersWithLocalConditions.Fld) [NumberField k] : StrongArtin₂.IndF k := fun E _ h η fo =>
  X.heckeCharacterInduction_of_ind i k ⟨E, h, η, BaseChangeAndInduction.QuadraticCharacterInduction.isUnitaryHeckeCharacter_of_isOfFinOrder fo⟩
theorem kernel (F : Type) [Field F] [NumberField F] (N : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ) (c : Continuous ρ) :
    Par.AdmKernel (fun _ _ => True) F N ρ :=
  have := AutomorphicRepComparison.Mod.fd_fixed ρ c
  ⟨IntermediateField.fixedField ρ.ker, inferInstance, NumberField.of_module_finite F _, inferInstance, IntermediateField.val _,
    trivial, AutomorphicRepComparison.Mod.fix_ker ρ c⟩
theorem main (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (T : Three) : TransfersOverAllFields.Main := by
  have kd := AdmissibleClasses.P.W.exactLiftPropertiesOfFrame_holds hG _ (fr T)
  obtain ⟨⟨⟨⟨⟨l, lg, M⟩, R, -, C⟩, -⟩, ⟨-, TA⟩, ru, lc⟩, TR⟩ := AdmissibleClasses.P.joint2 hG kd md (AdmissibleClasses.P.Y.mainCusp hG (cuspidalityCriterionFrame_all_fields hG T) kd md)
  refine ⟨l, lg, lc, ru, fun a ε rec h => ?_⟩
  obtain ⟨wd, I, cl, -⟩ := M a ε rec h
  refine ⟨wd, I, R a ε rec h, fun F _ _ => ?_⟩
  obtain ⟨t, s, r, b5, K⟩ := cl F trivial
  have b : StrongArtin F rec fun _ _ => True := fun N ρ c p ir _ => b5 N ρ c p ir (kernel F N ρ c)
  obtain ⟨c0, c⟩ := C a ε rec h F
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := c trivial
  exact ⟨⟨t, s, fun n π φ x y z H => r n π φ x y z (H.imp_right .inr), b, fun K' _ _ _ => K K' trivial⟩,
    ⟨c0, c1, c2, c3, c4, c5, fun K' _ _ _ => c6 K' trivial⟩, TA a ε rec h F trivial, TR a ε rec h F trivial,
    fun N ρ φ hc h1 ir hφ => artinL_of hG h F b N ρ φ hc h1 ir trivial hφ⟩
theorem two (T : Three) (k : CharactersWithLocalConditions.Fld) [NumberField k] : Two k := fun π n =>
  let ⟨_, _, h, t⟩ := T.tp k
  t4 T k π (tempered_ae_of_rank_le_six_of_tp SolubleTowers.M.I h t (TotallyRealFunctoriality.ofUnitaryCusp π) π.2.2 (by show π.1.1 ≤ 6; omega))
theorem st (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (i : Ind) (b : UnitaryWeakBaseChange) (F : Type) [Field F] [NumberField F] : CompletedLFunctionResults.SatoTate F ∧ CompletedLFunctionResults.TrichotomySatoTateRankTwo F :=
  SatoTate₂.sT2 F ((cusp (arthur_clozel_induction_baseChange i b) hG (cuspidalityCriterionFrame_all_fields hG (three i b)) (AdmissibleClasses.P.W.exactLiftPropertiesOfFrame_holds hG _ (fr (three i b)))).1.1 F fun _ _ _ => trivial)
theorem cor (hG : UnitarySimilitudeShimura.GaloisRepWeightZeroUnitary) (i : Ind) (b : UnitaryWeakBaseChange) : TransfersOverAllFields.Cor := fun F _ _ =>
  let ⟨k, _, ⟨s⟩⟩ := AutomorphicRepComparison.models.1 F
  ⟨StrongArtin₂.artin hG F k s (indF_of_ind i k), gl2 (two (three i b)) F, (st hG i b F).1, (st hG i b F).2, fun K _ _ _ => DedekindConjecture₂.dedekind_conjecture_relative_of_hol (StrongArtin₂.artin_holomorphy_rat_of_induction hG (indF_of_ind i _)) F K⟩
theorem top (i : Ind) (b : UnitaryWeakBaseChange) : TransfersOverAllFields.End := ⟨main ModusPonensForm.ga1 (three i b), cor ModusPonensForm.ga1 i b⟩
end FunctorialityAllFields
