import Gln.ArtinConjecture.GaloisFields.Parts.Part01Key09
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Filter Topology Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AdelicApproximationCoords
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.BoundedMeasurableKey

variable {k : Type} [Field k] [NumberField k] {r : ℕ} [IsTotallyComplex k]

def ec (p : InfinitePlace k) : p.Completion ≃+* ℂ :=
  NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex p)

def infinitePlaceComponent₂ (p : InfinitePlace k) : RamanujanSelberg.Ad k →+* ℂ :=
  (ec p).toRingHom.comp ((Pi.evalRingHom (fun w : InfinitePlace k => w.Completion) p).comp
    (RingHom.fst (InfiniteAdeleRing k) (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k)))

theorem evalInfinitePlace_apply (p : InfinitePlace k) (a : RamanujanSelberg.Ad k) : infinitePlaceComponent₂ p a = ec p (a.1 p) := rfl

variable (r) in
def complexComponentGL (p : InfinitePlace k) : RamanujanSelberg.G k r →* GL (Fin r) ℂ := Matrix.GeneralLinearGroup.map (infinitePlaceComponent₂ p)

theorem continuous_evalInfinitePlace₂ (p : InfinitePlace k) : Continuous (infinitePlaceComponent₂ (k := k) p) := by
  have : (infinitePlaceComponent₂ (k := k) p : RamanujanSelberg.Ad k → ℂ) = fun a => ec p (a.1 p) := rfl
  rw [this]
  exact (NumberField.InfinitePlace.Completion.isometryEquivComplexOfIsComplex
    (IsTotallyComplex.isComplex p)).continuous.comp ((continuous_apply p).comp continuous_fst)

theorem continuous_complexComponentGL (p : InfinitePlace k) : Continuous (complexComponentGL (k := k) r p) := by
  unfold complexComponentGL
  exact Continuous.units_map _ (Continuous.matrix_map continuous_id (continuous_evalInfinitePlace₂ p))

def ιp (p : InfinitePlace k) (x : ℂ) : RamanujanSelberg.Ad k :=
  (Pi.single (M := fun w : InfinitePlace k => w.Completion) p ((ec p).symm x), 0)

theorem evalInfinitePlace_single (p q : InfinitePlace k) (x : ℂ) : infinitePlaceComponent₂ q (ιp p x) = if q = p then x else 0 := by
  show ec q ((Pi.single (M := fun w : InfinitePlace k => w.Completion) p ((ec p).symm x)) q) = _
  by_cases h : q = p
  · subst h
    simp
  · simp [h]

theorem jC_val_apply (p : InfinitePlace k) (A : GL (Fin r) ℂ) (i j : Fin r) :
    (complexPlaceInclusion₂ p A).val i j = (1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j + ιp p (A.val i j - (1 : Matrix (Fin r) (Fin r) ℂ) i j) :=
  rfl

theorem complexComponentGL_complexEmbedding_val (p q : InfinitePlace k) (A : GL (Fin r) ℂ) (i j : Fin r) :
    (complexComponentGL r q (complexPlaceInclusion₂ p A)).val i j = if q = p then A.val i j else (1 : Matrix (Fin r) (Fin r) ℂ) i j := by
  show infinitePlaceComponent₂ q ((complexPlaceInclusion₂ p A).val i j) = _
  rw [jC_val_apply, map_add, evalInfinitePlace_single]
  by_cases h : q = p
  · simp only [h, if_true]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · simp only [h, if_false, add_zero]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem complexComponentGL_complexEmbedding (p q : InfinitePlace k) (A : GL (Fin r) ℂ) :
    complexComponentGL r q (complexPlaceInclusion₂ p A) = if q = p then A else 1 := by
  ext i j
  rw [complexComponentGL_complexEmbedding_val]
  by_cases h : q = p <;> simp [h]

end ArtinGaloisProofs.AdelicApproximationCoords
