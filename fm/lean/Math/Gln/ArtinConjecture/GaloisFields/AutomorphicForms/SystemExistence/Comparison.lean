import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.LocalTestFunctions
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain WithZeroMulInt
open scoped NNReal
noncomputable section
namespace ArtinGaloisProofs.TestSystemExistence
open DworkFamily.St ArtinGalois.PW ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Sx

theorem toNNReal_inj' {e e' : ℝ≥0} (he : e ≠ 0) (he' : e' ≠ 0) (h1 : 1 < e) (hee : e = e') {a b : WithZero (Multiplicative ℤ)}
    (h : toNNReal he a = toNNReal he' b) : a = b := by
  subst hee
  exact (toNNReal_strictMono h1).injective h

theorem testSystem_comparison_piece : AdelicConjugationCompatibleOfStandard := by
  intro hCS k _ _ hB c hc
  obtain ⟨hinv, hnorm⟩ := hCS k c hc
  refine ⟨hinv, fun x w => ?_⟩
  have h := hnorm x (conjOf w)
  rw [ArtinGaloisProofs.g1true.conjOf_conjOf] at h
  rw [NumberField.FinitePlace.norm_def, NumberField.FinitePlace.norm_def] at h
  have h' := NNReal.coe_injective h
  refine toNNReal_inj' _ _ (HeightOneSpectrum.one_lt_absNorm_nnreal (conjOf w)) ?_ h'
  rw [ArtinGaloisProofs.g1true.absNorm_conjOf]

end ArtinGaloisProofs.TestSystemExistence
