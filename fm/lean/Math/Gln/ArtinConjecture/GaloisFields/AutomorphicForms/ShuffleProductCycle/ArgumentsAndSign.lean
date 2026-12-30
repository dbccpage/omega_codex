import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.SimplexMeasurable
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6cyc2

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def sgn (X : Setup K N) : ℂ := (-1) ^ (X.Φ.card * (N * (N - 1) / 2))

def j0 (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) : X.ι := b.symm (Sum.inr (Sum.inr ()))

def F0 (X : Setup K N) (x x' : X.H) : X.ι → X.ι → ℂ := fun i j => X.form x x' i j

def A0 (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H))
    (c : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q' + 1) → X.H)) (t : Fin X.q → ℝ) (t' : Fin X.q' → ℝ) : X.ι → X.ι → X.ι → ℂ :=
  fun i => X.formDerivative (X.pt c'.2 t) (X.pt c.2 t')
    (Sum.elim (fun j => (c'.2 j.succ - c'.2 0, (0 : X.H)))
      (Sum.elim (fun j => ((0 : X.H), c.2 j.succ - c.2 0)) fun _ => ((0 : X.H), (0 : X.H))) (b i))

def rayCell (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit)
    (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (φ : Setup.Test (K := K) (N := N))
    (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H)) (c : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q' + 1) → X.H)) (v' v : X.δ → ℂ) : ℂ :=
  ∫ t in Setup.simp X.q, ∫ t' in Setup.simp X.q',
    ray (j0 X b) (X.frac P φ c'.1 c.1 v' v) (F0 X (X.pt c'.2 t) (X.pt c.2 t')) (A0 X b c' c t t')

theorem form_smul (X : Setup K N) (x x' : X.H) (r : ℝ) :
    F0 X x (r • x') = r • F0 X x x' := by
  funext i j
  simp only [F0, Setup.form, Matrix.of_apply, Pi.smul_apply, hermitianMatrix_smul₂, Matrix.smul_apply]
  split_ifs <;> simp [Complex.real_smul, mul_assoc]

theorem slots_eq (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) (c' : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q + 1) → X.H))
    (c : FiniteAdelicGeneralLinear₂ K N × (Fin (X.q' + 1) → X.H)) (t : Fin X.q → ℝ) (t' : Fin X.q' → ℝ) (r : ℝ) :
    (fun i => X.formDerivative (X.pt c'.2 t) (r • X.pt c.2 t')
      (Sum.elim (fun j => (c'.2 j.succ - c'.2 0, (0 : X.H)))
        (Sum.elim (fun j => ((0 : X.H), r • (c.2 j.succ - c.2 0))) fun _ => ((0 : X.H), X.pt c.2 t')) (b i))) =
    Function.update (r • A0 X b c' c t t') (j0 X b) (F0 X (X.pt c'.2 t) (X.pt c.2 t')) := by
  funext i
  by_cases hi : i = j0 X b
  · subst hi
    rw [Function.update_self]
    simp only [j0, Equiv.apply_symm_apply, Sum.elim_inr]
    funext k l
    simp only [F0, Setup.formDerivative, Setup.form, Matrix.of_apply, Pi.zero_apply, hermitianMatrix_zero₂, Matrix.mul_zero,
      Matrix.zero_mul, Matrix.zero_apply, mul_zero, sub_zero]
  · rw [Function.update_of_ne hi]
    have hb : b i ≠ Sum.inr (Sum.inr ()) := fun h => hi (by rw [j0, ← h, Equiv.symm_apply_apply])
    funext k l
    simp only [A0, Pi.smul_apply]
    rcases h : b i with j | j | u
    · simp only [Sum.elim_inl, Setup.formDerivative, Pi.smul_apply, hermitianMatrix_smul₂, Pi.zero_apply, hermitianMatrix_zero₂]
      split_ifs <;> simp [Complex.real_smul, Matrix.mul_assoc] <;> ring
    · simp only [Sum.elim_inr, Sum.elim_inl, Setup.formDerivative, Pi.smul_apply, hermitianMatrix_smul₂, Pi.zero_apply, hermitianMatrix_zero₂]
      split_ifs <;> simp [Complex.real_smul, Matrix.mul_assoc] <;> ring
    · exact absurd h hb

end ArtinGaloisProofs.z6cyc2
