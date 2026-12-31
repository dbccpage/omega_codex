import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.KirillovNorm
import Gln.ArtinConjecture.GaloisFields.Combinatorics.SchurFunctions.UnitaryCauchySum
set_option autoImplicit false
open Finset Matrix
open scoped ComplexConjugate
noncomputable section

theorem ArtinGaloisProofs.CauchyIdentityIntegerWeights.schurIntWeight_ext0 {m : ℕ} (b : Fin m → ℕ) (α : Fin (m + 1) → ℂ) :
    ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.schurIntWeight (ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.intSnocZero b) α = RankinSelbergTheory.JT (ArtinGaloisProofs.CauchyIdentityIntegerWeights.ex b) α := by
  have e : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.intSnocZero b = ArtinGaloisProofs.CauchyIdentityIntegerWeights.ex b := rfl
  rw [ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.schurIntWeight, e, ArtinGaloisProofs.CauchyIdentityIntegerWeights.ex_last, zpow_zero, one_mul, RankinSelbergTheory.JT]
  congr 1; ext i j
  simp only [of_apply, sub_zero]; rfl

theorem ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.cauchyTr_holds : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.CauchyTr := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.CauchyTr
  intro m q α hq hα
  have := ArtinGaloisProofs.CauchyIdentityIntegerWeights.main m q α hq hα
  simp only [← ArtinGaloisProofs.CauchyIdentityIntegerWeights.schurIntWeight_ext0] at this
  exact this
