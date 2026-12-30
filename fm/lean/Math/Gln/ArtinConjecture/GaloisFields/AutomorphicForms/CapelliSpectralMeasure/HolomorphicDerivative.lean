import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.DerivativeWords
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

lemma unit_congr {A B : Matrix (Fin r) (Fin r) ℂ} (h : A = B) :
    (Matrix.isUnit_exp A).unit = (Matrix.isUnit_exp B).unit := by subst h; rfl

lemma lie_neg (p : InfinitePlace k) (X : Matrix (Fin r) (Fin r) ℂ) (φ : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) :
    RamanujanSelberg.lie (complexPlaceInclusion₂ p) (-X) φ g = -RamanujanSelberg.lie (complexPlaceInclusion₂ p) X φ g := by
  unfold RamanujanSelberg.lie
  have e : (fun t : ℝ => φ (g * complexPlaceInclusion₂ p (Matrix.isUnit_exp ((t : ℂ) • -X)).unit)) =
      fun t : ℝ => (fun s : ℝ => φ (g * complexPlaceInclusion₂ p (Matrix.isUnit_exp ((s : ℂ) • X)).unit)) (-t) := by
    funext t
    simp only
    rw [unit_congr (show ((t : ℂ) • -X) = (((-t : ℝ) : ℂ) • X) by push_cast; simp)]
  have h2 := deriv_comp_neg (f := fun s : ℝ => φ (g * complexPlaceInclusion₂ p (Matrix.isUnit_exp ((s : ℂ) • X)).unit)) (x := (0 : ℝ))
  rw [neg_zero] at h2
  rw [e]; exact h2

lemma exp_map_conj (A : Matrix (Fin r) (Fin r) ℂ) :
    (NormedSpace.exp A).map (starRingEnd ℂ) = NormedSpace.exp (A.map (starRingEnd ℂ)) := by
  have h : ∀ M : Matrix (Fin r) (Fin r) ℂ, M.map (starRingEnd ℂ) = Mᴴᵀ := by
    intro M; ext i j; simp [conjTranspose_apply]
  rw [h, h, ← Matrix.exp_conjTranspose, ← Matrix.exp_transpose]

lemma lie_conj (p : InfinitePlace k) (X : Matrix (Fin r) (Fin r) ℂ) (φ : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) :
    RamanujanSelberg.lie ((complexPlaceInclusion₂ p).comp (GeneralLinearGroup.map (starRingEnd ℂ))) X φ g =
      RamanujanSelberg.lie (complexPlaceInclusion₂ p) (X.map (starRingEnd ℂ)) φ g := by
  unfold RamanujanSelberg.lie
  congr 1; funext t
  simp only [MonoidHom.comp_apply]
  congr 3
  apply Units.ext
  change (NormedSpace.exp ((t : ℂ) • X)).map (starRingEnd ℂ) = _
  rw [exp_map_conj]
  congr 1; ext i j; simp

end ArtinGaloisProofs.CapelliSmoothing

namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

lemma single_map_conj (a b : Fin r) (c : ℂ) :
    (Matrix.single a b c).map (starRingEnd ℂ) = Matrix.single a b (starRingEnd ℂ c) := by
  ext i j; simp only [Matrix.map_apply, Matrix.single_apply]; split_ifs <;> simp

lemma single_neg' (a b : Fin r) (c : ℂ) : Matrix.single a b (-c) = -Matrix.single a b c := by
  ext i j; simp only [Matrix.neg_apply, Matrix.single_apply]; split_ifs <;> simp

lemma der_one (x : LieAlgebraBasisIndex k r) (φ : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) : der [x] φ g = RamanujanSelberg.lie (complexPlaceInclusion₂ x.1) x.X φ g := rfl

lemma holomorphicDerivative_eq_real_add_imag (p : InfinitePlace k) (cj : Bool) (a b : Fin r) (φ : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) :
    RamanujanSelberg.elementaryLieDerivative (jJ p cj) a b φ g = (1 / 2 : ℂ) * der [((p, a, b, false) : LieAlgebraBasisIndex k r)] φ g +
      ((if cj then I else -I) / 2) * der [((p, a, b, true) : LieAlgebraBasisIndex k r)] φ g := by
  unfold RamanujanSelberg.elementaryLieDerivative
  rw [der_one, der_one, Complex.finrank_real_complex]
  cases cj
  · simp only [jJ, LieAlgebraBasisIndex.X, Bool.false_eq_true, if_false, if_true, RCLike.I_to_complex]
    push_cast; ring
  · simp only [jJ, LieAlgebraBasisIndex.X, if_true, if_false, Bool.false_eq_true, RCLike.I_to_complex, lie_conj, single_map_conj,
      map_one, Complex.conj_I, single_neg', lie_neg]
    push_cast; ring

end ArtinGaloisProofs.CapelliSmoothing
