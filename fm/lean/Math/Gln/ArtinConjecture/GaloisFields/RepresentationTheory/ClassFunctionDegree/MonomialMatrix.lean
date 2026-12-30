import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.ClassFunctionDegree.TraceSpan
set_option autoImplicit false
open Finset
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ClassFunctionDegree
open ArtinGalois.AW ArtinGalois.BalanceStatements

def MonomialMatrix {N : ℕ} (σ : Equiv.Perm (Fin N)) (s : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b => if σ a = b then s a else 0

theorem monomialMatrix_conj_diagonal {N : ℕ} (σ : Equiv.Perm (Fin N)) (s d : Fin N → ℂ) :
    MonomialMatrix σ s * Matrix.diagonal d * star (MonomialMatrix σ s) =
      Matrix.diagonal (fun a => s a * d (σ a) * star (s a)) := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply, MonomialMatrix, Matrix.of_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (σ a)]
  · by_cases hab : a = b
    · subst hab; simp
    · have : σ b ≠ σ a := fun h => hab (σ.injective h).symm
      simp [hab, this]
  · intro k _ hk; simp [Ne.symm hk]
  · simp

theorem monomialMatrix_mem_unitaryGroup {N : ℕ} (σ : Equiv.Perm (Fin N)) (s : Fin N → ℂ) (hs : ∀ a, s a * star (s a) = 1) :
    MonomialMatrix σ s ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h := monomialMatrix_conj_diagonal σ s (fun _ => 1)
  have e1 : (fun a => s a * (fun _ => (1 : ℂ)) (σ a) * star (s a)) = fun _ => 1 := by
    funext a; rw [mul_one]; exact hs a
  rw [e1, Matrix.diagonal_one, Matrix.mul_one] at h
  exact h

theorem diag_unit {N : ℕ} (A : Matrix.unitaryGroup (Fin N) ℂ) (hA : (A : Matrix (Fin N) (Fin N) ℂ).IsDiag)
    (a : Fin N) : star (A.val a a) * A.val a a = 1 := by
  have h := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self A) a) a
  rw [Matrix.mul_apply, Finset.sum_eq_single a] at h
  · simpa [Matrix.star_apply] using h
  · intro k _ hk; simp [Matrix.star_apply, hA hk]
  · simp

theorem diag_ne {N : ℕ} (A : Matrix.unitaryGroup (Fin N) ℂ) (hA : (A : Matrix (Fin N) (Fin N) ℂ).IsDiag)
    (a : Fin N) : A.val a a ≠ 0 := by
  intro h; have := diag_unit A hA a; rw [h, mul_zero] at this; exact zero_ne_one this

theorem diag_star {N : ℕ} (A : Matrix.unitaryGroup (Fin N) ℂ) (hA : (A : Matrix (Fin N) (Fin N) ℂ).IsDiag)
    (a : Fin N) : star (A.val a a) = (A.val a a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (diag_unit A hA a)

theorem zpow_diag (n : ℕ) (sp : Prop) (g : grp n sp) (hg : g.val.val.IsDiag) (m : ℤ) :
    (g ^ m).val.val = Matrix.diagonal (fun a => g.val.val a a ^ m) := by
  have hd : g.val.val = Matrix.diagonal (fun a => g.val.val a a) := hg.diagonal_diag.symm
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one]
    show (g ^ (k : ℤ)).val.val * g.val.val = _
    rw [ih, hd, Matrix.diagonal_mul_diagonal]
    congr 1; funext a
    simp only [Matrix.diagonal_apply_eq]
    rw [zpow_add_one₀ (diag_ne g.val hg a)]
  | pred k ih =>
    rw [zpow_sub_one]
    show (g ^ (-(k : ℤ))).val.val * star g.val.val = _
    rw [ih, hd, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; funext a
    simp only [Pi.star_apply, Matrix.diagonal_apply_eq]
    rw [diag_star g.val hg a, zpow_sub_one₀ (diag_ne g.val hg a)]

theorem trace_zpow_diag (n : ℕ) (sp : Prop) (g : grp n sp) (hg : g.val.val.IsDiag) (m : ℤ) :
    ((g ^ m).val.val).trace = ∑ a, g.val.val a a ^ m := by
  rw [zpow_diag n sp g hg, Matrix.trace_diagonal]

theorem conj_val (n : ℕ) (sp : Prop) (w g : grp n sp) :
    (w * g * w⁻¹).val.val = w.val.val * g.val.val * star w.val.val := rfl

theorem laurentMonomial_single {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → ℂ) (a : ι) (k : ℤ) :
    monR y (Pi.single a k) = y a ^ k := by
  unfold monR
  rw [Finset.prod_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem deg_single {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι) (k : ℤ) :
    deg (Pi.single a k : ι → ℤ) = k.natAbs := by
  unfold deg
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

end ArtinGaloisProofs.ClassFunctionDegree
