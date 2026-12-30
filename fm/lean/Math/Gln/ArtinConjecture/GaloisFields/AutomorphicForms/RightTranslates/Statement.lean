import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RightTranslates.FiniteAndArchimedean
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

def LieDerivativeRealLinear : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyComplex k] (r : ℕ) (w : InfinitePlace k)
  (F : RamanujanSelberg.G k r → ℂ), (∀ a : LieAlgebraBasisIndex k r, a.1 = w → Continuous (RamanujanSelberg.lie (complexPlaceInclusion₂ w) a.X F) ∧
      ∀ g, DifferentiableAt ℝ (fun t : ℝ => F (g * complexPlaceInclusion₂ w (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) 0) →
    ∀ (Y : Matrix (Fin r) (Fin r) ℂ) (g : RamanujanSelberg.G k r),
      HasDerivAt (fun t : ℝ => F (g * complexPlaceInclusion₂ w (Matrix.isUnit_exp ((t : ℂ) • Y)).unit))
        (∑ i, ∑ j, (((Y i j).re : ℂ) * RamanujanSelberg.lie (complexPlaceInclusion₂ w) (Matrix.single i j 1) F g +
          ((Y i j).im : ℂ) * RamanujanSelberg.lie (complexPlaceInclusion₂ w) (Matrix.single i j Complex.I) F g)) 0

def RightTranslateHasLevel : Prop := ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (c : RamanujanSelberg.G k r) (L : ℕ), 0 < L →
  ∃ L' : ℕ, 0 < L' ∧ ∀ f : RamanujanSelberg.G k r → ℂ, Lev L f → Lev L' (fun x => f (x * c))

theorem goodUnderRightTranslation_of (h1 : LieDerivativeRealLinear) (h2 : RightTranslateHasLevel) : Mo.GoodUnderRightTranslation := by
  intro k _ _ _ r Z hr φ g hφ
  exact ArtinGaloisProofs.RightTranslatePreservesGood.goodTr (fun w => h1 k r w) (h2 k r) φ g hφ

end ArtinGalois.AutomorphicHeckeAnalysis
