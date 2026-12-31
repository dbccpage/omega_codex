import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.GaussLemma
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.PartialDerivatives
import Mathlib

open MvPolynomial

noncomputable section

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K]

def mvPolyGaussNorm {n : ℕ} (P : MvPolynomial (Fin n) K) : ℝ :=
  ((P.support.sup fun m => ‖P.coeff m‖₊ : NNReal) : ℝ)

abbrev MvRationalFunctionField (d : ℕ) := FractionRing (MvPolynomial (Fin (d + 1)) K)

theorem rationalGaussAbs_exists (d : ℕ) :
    ∃ v : AbsoluteValue (MvRationalFunctionField K d) ℝ, IsNonarchimedean (v : MvRationalFunctionField K d → ℝ) ∧
      ∀ p q : MvPolynomial (Fin (d + 1)) K, q ≠ 0 →
        v (algebraMap _ (MvRationalFunctionField K d) p / algebraMap _ (MvRationalFunctionField K d) q) =
          mvPolyGaussNorm K p / mvPolyGaussNorm K q := by
  exact exists_absoluteValue_extending_gauss_norm K d

def rationalGaussAbs (d : ℕ) : AbsoluteValue (MvRationalFunctionField K d) ℝ :=
  Classical.choose (rationalGaussAbs_exists K d)

abbrev GaussCompletion (d : ℕ) := UniformSpace.Completion (WithAbs (rationalGaussAbs K d))

def toGaussCompletion (d : ℕ) : MvRationalFunctionField K d →+* GaussCompletion K d :=
  (UniformSpace.Completion.coeRingHom).comp (WithAbs.equiv (rationalGaussAbs K d)).symm.toRingHom

def gaussCompletionVar (d : ℕ) (j : Fin (d + 1)) : GaussCompletion K d :=
  toGaussCompletion K d (algebraMap _ (MvRationalFunctionField K d) (X j : MvPolynomial (Fin (d + 1)) K))

def gaussCompletionConst (d : ℕ) : K →+* GaussCompletion K d :=
  (toGaussCompletion K d).comp (algebraMap K (MvRationalFunctionField K d))

theorem gaussCompletionPderiv_exists (d : ℕ) (j : Fin (d + 1)) :
    ∃ D : GaussCompletion K d → GaussCompletion K d, Continuous D ∧
      ∀ p q : MvPolynomial (Fin (d + 1)) K, q ≠ 0 →
        D (toGaussCompletion K d (algebraMap _ _ p / algebraMap _ _ q)) =
          toGaussCompletion K d (algebraMap _ _ (pderiv j p * q - p * pderiv j q) /
            algebraMap _ _ (q ^ 2)) := by
  exact exists_pderiv_extension_to_gauss_completion K d j (rationalGaussAbs K d) (Classical.choose_spec (rationalGaussAbs_exists K d)).2

def gaussCompletionPderiv (d : ℕ) (j : Fin (d + 1)) : GaussCompletion K d → GaussCompletion K d :=
  Classical.choose (gaussCompletionPderiv_exists K d j)

def omitVarsSubfield (d : ℕ) (J : Set (Fin (d + 1))) : Subfield (MvRationalFunctionField K d) :=
  Subfield.closure (Set.range (algebraMap K (MvRationalFunctionField K d)) ∪
    (fun l => algebraMap _ (MvRationalFunctionField K d) (X l : MvPolynomial (Fin (d + 1)) K)) '' Jᶜ)

def omitVarsClosure (d : ℕ) (J : Set (Fin (d + 1))) : Set (GaussCompletion K d) :=
  closure (toGaussCompletion K d '' (omitVarsSubfield K d J : Set (MvRationalFunctionField K d)))

end
