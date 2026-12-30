import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.SchwartzAndHaar

open Filter Complex Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaMinorBound
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

abbrev S (n j : ℕ) : Type := {l : Fin n // j ≤ l.val}

def sb (j : ℕ) (M : Matrix (Fin n) (Fin n) 𝕜) : Matrix (S n j) (S n j) 𝕜 := M.submatrix Subtype.val Subtype.val

lemma lowerRightBlock_mul_conjTranspose (j : ℕ) (M : Matrix (Fin n) (Fin n) 𝕜) (h : ∀ a b : Fin n, j ≤ a.val → b.val < j → M a b = 0) :
    sb j (M * Mᴴ) = sb j M * (sb j M)ᴴ := by
  ext a b
  simp only [sb, submatrix_apply, mul_apply, conjTranspose_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun c : Fin n => j ≤ c.val)]
  have : ∑ i : {x : Fin n // ¬ j ≤ x.val}, M a.val i.val * star (M b.val i.val) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [h a.val i.val a.2 (not_le.mp i.2)]; simp
  rw [this, add_zero]

lemma nrm (z w : 𝕜) (h : z * star z = w * star w) : ‖z‖ = ‖w‖ := by
  rw [RCLike.star_def, RCLike.mul_conj, RCLike.mul_conj] at h
  have h2 : ‖z‖ ^ 2 = ‖w‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

theorem main : BlockLowerTriangularMinors := by
  intro 𝕜 _ n X y o t hy ho hX hlow j hj
  set A : Matrix (Fin n) (Fin n) 𝕜 := y.val * (dg t).val with hA
  have hAe : ∀ a c, A a c = y.val a c * (t c).val := fun a c => by
    simp only [hA, dg]; rw [mul_diagonal]
  have hXA : X.val = A * o.val := by rw [hX]; simp [hA]
  have hXX : X.val * X.valᴴ = A * Aᴴ := by
    rw [hXA, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc o.val, ho, Matrix.one_mul]
  have hA0 : ∀ a c : Fin n, c < a → A a c = 0 := fun a c h => by
    rw [hAe, hy a c h.le, if_neg h.ne']; simp
  have e1 := lowerRightBlock_mul_conjTranspose j X.val hj
  have e2 := lowerRightBlock_mul_conjTranspose j A fun a b ha hb => hA0 a b (Fin.lt_def.mpr (lt_of_lt_of_le hb ha))
  rw [hXX, e2] at e1
  have e3 := congrArg Matrix.det e1
  rw [det_mul, det_mul, det_conjTranspose, det_conjTranspose] at e3
  have e4 := nrm _ _ e3
  have dA : (sb j A).det = ∏ l : S n j, (t l.val).val := by
    rw [det_of_upperTriangular (fun a b h => hA0 a.val b.val h)]
    refine Finset.prod_congr rfl fun l _ => ?_
    simp only [sb, submatrix_apply]
    rw [hAe, hy l.val l.val le_rfl]; simp
  have dX : (sb j X.val).det = ∏ l : S n j, X.val l.val l.val := by
    rw [det_of_lowerTriangular _ (fun a b h => hlow a.val b.val h)]
    rfl
  rw [dA, dX, norm_prod, norm_prod] at e4
  rw [Finset.prod_subtype (p := fun l : Fin n => j ≤ l.val) _ (by simp) (fun l => ‖(t l).val‖),
    Finset.prod_subtype (p := fun l : Fin n => j ≤ l.val) _ (by simp) (fun l => ‖X.val l l‖)]
  exact e4

end GeneralLinearForms.Proofs₂.IwasawaMinorBound
