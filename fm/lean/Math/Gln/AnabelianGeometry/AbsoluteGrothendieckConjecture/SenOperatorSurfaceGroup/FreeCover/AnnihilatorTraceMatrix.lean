import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.AnnihilatorTrace

namespace AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces

open Matrix Module Polynomial

variable {K : Type} [Field K]

theorem transpose_aeval_matrix {e : ℕ} (T : Matrix (Fin e) (Fin e) K) (f : K[X]) :
    (aeval T f)ᵀ = aeval Tᵀ f := by
  induction f using Polynomial.induction_on with
  | C c =>
    simp only [aeval_C, Algebra.algebraMap_eq_smul_one, transpose_smul, transpose_one]
  | add f g hf hg => rw [map_add, map_add, transpose_add, hf, hg]
  | monomial n c ih =>
    rw [show C c * X ^ (n + 1) = X * (C c * X ^ n) by ring, map_mul (aeval T) X (C c * X ^ n),
      map_mul (aeval Tᵀ) X (C c * X ^ n), aeval_X, aeval_X, transpose_mul, ih]
    calc aeval Tᵀ (C c * X ^ n) * Tᵀ = aeval Tᵀ ((C c * X ^ n) * X) := by
          rw [map_mul (aeval Tᵀ) (C c * X ^ n) X, aeval_X]
      _ = aeval Tᵀ (X * (C c * X ^ n)) := by rw [mul_comm]
      _ = Tᵀ * aeval Tᵀ (C c * X ^ n) := by rw [map_mul (aeval Tᵀ) X (C c * X ^ n), aeval_X]

def rowAnnihilator {e m : ℕ} (y : Fin m → Fin e → K) : Submodule K (Fin e → K) where
  carrier := {v | ∀ t, v ⬝ᵥ y t = 0}
  add_mem' := by
    intro v w hv hw t
    rw [add_dotProduct, hv t, hw t, add_zero]
  zero_mem' := fun t => zero_dotProduct _
  smul_mem' := by
    intro c v hv t
    rw [smul_dotProduct, hv t, smul_zero]

theorem cusp_mat {e d m : ℕ} (T : Matrix (Fin e) (Fin e) K) (y : Fin m → Fin e → K)
    (hy : ∀ t, T *ᵥ y t = y t) (w : Fin d → Fin e → K) (u : Fin e → K) (k a : Fin d → K)
    (hwY : ∀ i t, w i ⬝ᵥ y t = 0) (huY : ∀ t, u ⬝ᵥ y t = 0)
    (hw : ∀ i, w i ᵥ* T = k i • w i + a i • u) (hu : u ᵥ* T = 0)
    (hind : ∀ (c : Fin d → K) (b : K), ∑ i, c i • w i + b • u = 0 → c = 0 ∧ b • u = 0)
    (hspan : ∀ v : Fin e → K, (∀ t, v ⬝ᵥ y t = 0) →
      ∃ (c : Fin d → K) (b : K), v = ∑ i, c i • w i + b • u)
    (f : K[X]) (h0 : f.eval 0 = 0) (h1 : f.eval 1 = 0) :
    Matrix.trace (aeval T f) = ∑ i, f.eval (k i) := by
  set L : (Fin e → K) →ₗ[K] (Fin e → K) := Matrix.toLin' Tᵀ with hLdef
  have hLv : ∀ v, L v = v ᵥ* T := fun v => by rw [hLdef, Matrix.toLin'_apply, mulVec_transpose]
  have htr : Matrix.trace (aeval T f) = LinearMap.trace K _ (aeval L f) := by
    rw [← Matrix.trace_transpose, transpose_aeval_matrix, ← Matrix.trace_toLin'_eq]
    congr 1
    have := aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := K) (n := Fin e)) Tᵀ f
    exact this.symm
  rw [htr]
  refine cusp_end L (rowAnnihilator y) (fun v t => ?_) w u k a (fun i => hwY i) huY
    (fun i => by rw [hLv, hw i]) (by rw [hLv, hu]) hind (fun v hv => hspan v hv) f h0 h1
  rw [sub_dotProduct, hLv, ← dotProduct_mulVec, hy t, sub_self]

end AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces
