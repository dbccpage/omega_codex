import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UniformModerateGrowth.IteratedDifferences
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.EigenfunctionModule
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Filter Topology Set Matrix NumberField
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.ArchimedeanOneParameterSmoothness
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] {N : ℕ}

def ComplexPlacesEmbedding (k : Type) [Field k] [NumberField k] (N : ℕ) : ComplexGLProduct (AutomorphicRepresentationsGL.CP k) N →* UnitaryConverseTheorem.GLAdeles k N where
  toFun c := ((1, c), 1)
  map_one' := rfl
  map_mul' c d := by ext <;> simp

theorem complexPlacesEmbedding_apply (c : ComplexGLProduct (AutomorphicRepresentationsGL.CP k) N) : ComplexPlacesEmbedding k N c = ((1, c), 1) := rfl

theorem continuous_Yh : Continuous (ComplexPlacesEmbedding k N) :=
  (continuous_const.prodMk continuous_id).prodMk continuous_const

variable [IsTotallyComplex k]

theorem isC (w : InfinitePlace k) : w.IsComplex := IsTotallyComplex.isComplex w

theorem realPlaces_pi_subsingleton (f g : AutomorphicRepresentationsGL.RP k → GL (Fin N) ℝ) : f = g := by
  funext w
  exact absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (isC w.1))

theorem complexPlaceEmbedding_entry_fst (w : InfinitePlace k) (m : GL (Fin N) ℂ) (i j : Fin N) :
    (((complexPlaceInclusion₂ w m : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).1 =
      ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).1 +
      (show InfiniteAdeleRing k from Pi.single w ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (isC w)).symm
        (((m : Matrix (Fin N) (Fin N) ℂ) - 1) i j))) := rfl

theorem complexPlaceEmbedding_entry_snd (w : InfinitePlace k) (m : GL (Fin N) ℂ) (i j : Fin N) :
    (((complexPlaceInclusion₂ w m : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).2 =
      ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).2 + 0 := rfl

theorem equiv_complexPlaceEmbedding (e : RamanujanSelberg.G k N ≃ₜ* UnitaryConverseTheorem.GLAdeles k N) (he : RamanujanSelberg.IsAdelicModelComparison e) (w : InfinitePlace k) (m : GL (Fin N) ℂ) :
    e (complexPlaceInclusion₂ w m) = ComplexPlacesEmbedding k N (Pi.mulSingle ⟨w, isC w⟩ m) := by
  obtain ⟨h1, h2, h3⟩ := he (complexPlaceInclusion₂ w m)
  rw [complexPlacesEmbedding_apply]
  refine Prod.ext (Prod.ext (realPlaces_pi_subsingleton _ _) ?_) ?_
  · funext w'
    rw [h2 w']
    apply Units.ext
    ext i j
    show (InfinitePlace.Completion.ringEquivComplexOfIsComplex w'.2) ((((complexPlaceInclusion₂ w m : RamanujanSelberg.G k N) :
      Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).1 w'.1) = _
    have hone : ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).1 w'.1 =
        (InfinitePlace.Completion.ringEquivComplexOfIsComplex w'.2).symm ((1 : Matrix (Fin N) (Fin N) ℂ) i j) := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h] <;> rfl
    rw [complexPlaceEmbedding_entry_fst]
    dsimp only
    by_cases hw : w'.1 = w
    · subst hw
      have : w' = ⟨w'.1, isC w'.1⟩ := rfl
      rw [← this, Pi.mulSingle_eq_same]
      show (InfinitePlace.Completion.ringEquivComplexOfIsComplex w'.2)
        (((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).1 w'.1 +
          Pi.single (M := fun v : InfinitePlace k => v.Completion) w'.1
            ((InfinitePlace.Completion.ringEquivComplexOfIsComplex w'.2).symm
            (((m : Matrix (Fin N) (Fin N) ℂ) - 1) i j)) w'.1) = _
      rw [hone, Pi.single_eq_same, ← map_add, RingEquiv.apply_symm_apply, Matrix.sub_apply]
      ring
    · have hne : w' ≠ ⟨w, isC w⟩ := fun h => hw (by rw [h])
      rw [Pi.mulSingle_eq_of_ne hne, Units.val_one]
      show (InfinitePlace.Completion.ringEquivComplexOfIsComplex w'.2)
        (((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).1 w'.1 +
          Pi.single (M := fun v : InfinitePlace k => v.Completion) w
            ((InfinitePlace.Completion.ringEquivComplexOfIsComplex (isC w)).symm
            (((m : Matrix (Fin N) (Fin N) ℂ) - 1) i j)) w'.1) = _
      rw [hone, Pi.single_eq_of_ne hw, add_zero, RingEquiv.apply_symm_apply]
  · rw [h3]
    apply Units.ext
    refine Matrix.ext fun i j => ?_
    show (((complexPlaceInclusion₂ w m : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).2 = _
    rw [complexPlaceEmbedding_entry_snd, add_zero]
    simp only [Matrix.one_apply, Units.val_one]
    split_ifs <;> rfl

end ArtinGaloisProofs.ArchimedeanOneParameterSmoothness
