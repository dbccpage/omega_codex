import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SobolevWhittaker.ExponentialCoordinates
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Matrix.Norms.Operator Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerSobolevBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

abbrev InfinitePlaceMatrices (k : Type) [Field k] [NumberField k] (r : ℕ) :=
  (AutomorphicRepresentationsGL.RP k → Fin r → Fin r → ℝ) × (AutomorphicRepresentationsGL.CP k → Fin r → Fin r → ℂ)

instance empty_case : IsEmpty (AutomorphicRepresentationsGL.RP k) := ⟨fun w => (NumberField.InfinitePlace.not_isReal_iff_isComplex.2
  (IsTotallyComplex.isComplex w.1)) w.2⟩

def cw (t : LieAlgebraBasisIndex k r → ℝ) : InfinitePlaceMatrices k r :=
  (0, fun w i j => (t (w.1, i, j, false) : ℂ) + (t (w.1, i, j, true) : ℂ) * Complex.I)

def cwL : (LieAlgebraBasisIndex k r → ℝ) ≃ₗ[ℝ] InfinitePlaceMatrices k r where
  toFun := cw
  invFun p := fun a => if a.2.2.2 then (p.2 ⟨a.1, IsTotallyComplex.isComplex a.1⟩ a.2.1 a.2.2.1).im
    else (p.2 ⟨a.1, IsTotallyComplex.isComplex a.1⟩ a.2.1 a.2.2.1).re
  map_add' x y := by
    refine Prod.ext (Subsingleton.elim _ _) (funext fun w => funext fun i => funext fun j => ?_)
    simp only [cw, Prod.snd_add, Pi.add_apply, Complex.ofReal_add]; ring
  map_smul' c x := by
    refine Prod.ext (Subsingleton.elim _ _) (funext fun w => funext fun i => funext fun j => ?_)
    simp only [cw, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
      Complex.real_smul]; ring
  left_inv t := by
    funext a
    obtain ⟨v, i, j, b⟩ := a
    cases b <;> simp [cw]
  right_inv p := by
    refine Prod.ext (Subsingleton.elim _ _) (funext fun w => funext fun i => funext fun j => ?_)
    simp only [cw, Bool.false_eq_true, if_false, if_true]
    have : (⟨w.1, IsTotallyComplex.isComplex w.1⟩ : AutomorphicRepresentationsGL.CP k) = w := Subtype.ext rfl
    rw [this]
    exact Complex.re_add_im _

def cwE : (LieAlgebraBasisIndex k r → ℝ) ≃L[ℝ] InfinitePlaceMatrices k r := cwL.toContinuousLinearEquiv

def ιL : ComplexPlaceMatrices k r →ₗ[ℝ] InfinitePlaceMatrices k r where
  toFun p := (0, fun w i j => p w i j)
  map_add' x y := Prod.ext (by simp) rfl
  map_smul' c x := Prod.ext (by simp) rfl

def ιC : ComplexPlaceMatrices k r →L[ℝ] InfinitePlaceMatrices k r := ⟨ιL, LinearMap.continuous_of_finiteDimensional _⟩

theorem deriv_apply_eq_sum_generatorTangentVector : ∀ (l : List (LieAlgebraBasisIndex k r)) (t : LieAlgebraBasisIndex k r → ℝ), OneParameterProductDeriv l t = (l.map fun a => t a • GeneratorTangentVector a).sum
  | [], t => rfl
  | a :: l, t => by
      rw [List.map_cons, List.sum_cons, ← deriv_apply_eq_sum_generatorTangentVector l t]
      rfl

theorem iotaC_Dl_lets_eq_cwE (t : LieAlgebraBasisIndex k r → ℝ) : ιC (OneParameterProductDeriv lets t) = cwE t := by
  rw [deriv_apply_eq_sum_generatorTangentVector, lets, Finset.sum_map_toList]
  refine Prod.ext (Subsingleton.elim _ _) (funext fun w => funext fun i => funext fun j => ?_)
  show (∑ a : LieAlgebraBasisIndex k r, t a • GeneratorTangentVector a) w i j = (t (w.1, i, j, false) : ℂ) + (t (w.1, i, j, true) : ℂ) * Complex.I
  simp only [Finset.sum_apply, Matrix.sum_apply]
  rw [Finset.sum_eq_add (w.1, i, j, false) (w.1, i, j, true) (by simp)]
  · simp [GeneratorTangentVector, LieAlgebraBasisIndex.X, Matrix.single_apply]
  · rintro ⟨v, i', j', b⟩ _ ⟨h1, h2⟩
    have hz : GeneratorTangentVector (k := k) (r := r) (v, i', j', b) w i j = 0 := by
      simp only [GeneratorTangentVector, LieAlgebraBasisIndex.X]
      by_cases h : v = w.1
      · rw [if_pos h, Matrix.single_apply, if_neg]
        rintro ⟨rfl, rfl⟩
        cases b
        · exact h1 (by rw [h])
        · exact h2 (by rw [h])
      · rw [if_neg h]; rfl
    show t _ • GeneratorTangentVector _ w i j = 0
    rw [hz, smul_zero]
  · simp
  · simp

def ExponentialCoordinateMap (t : LieAlgebraBasisIndex k r → ℝ) : InfinitePlaceMatrices k r := ιC (OneParameterProduct lets t)

theorem hasStrictFDerivAt_Fm : HasStrictFDerivAt (ExponentialCoordinateMap (k := k) (r := r)) ((cwE (k := k) (r := r)) : (LieAlgebraBasisIndex k r → ℝ) →L[ℝ] InfinitePlaceMatrices k r) 0 := by
  have := ιC.hasStrictFDerivAt.comp (0 : LieAlgebraBasisIndex k r → ℝ) (Gl_deriv (lets (k := k) (r := r)))
  refine this.congr_fderiv ?_
  ext1 t
  exact iotaC_Dl_lets_eq_cwE t

end ArtinGaloisProofs.WhittakerSobolevBound
