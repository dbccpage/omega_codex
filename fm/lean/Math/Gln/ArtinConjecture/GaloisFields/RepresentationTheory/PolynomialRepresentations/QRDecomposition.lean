import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.MvPolynomial.Basic
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.z6pol

variable {N : ℕ}

theorem qr (x : Matrix (Fin N) (Fin N) ℂ) : ∃ k b : Matrix (Fin N) (Fin N) ℂ,
    x = k * b ∧ b.BlockTriangular id ∧ kᴴ * k = 1 ∧ ∀ i j, ‖k i j‖ ≤ 1 := by
  let f : Fin N → EuclideanSpace ℂ (Fin N) := fun j => WithLp.toLp 2 (fun r => x r j)
  let e := InnerProductSpace.gramSchmidtOrthonormalBasis (finrank_euclideanSpace (𝕜 := ℂ) (ι := Fin N)) f
  refine ⟨Matrix.of fun r i => e i r, Matrix.of fun i j => inner ℂ (e i) (f j), ?_, ?_, ?_, ?_⟩
  · ext r j
    have h := congrArg (fun y : EuclideanSpace ℂ (Fin N) => y r) (e.sum_repr' (f j))
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    refine (show x r j = (f j).ofLp r from rfl).trans ?_
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · intro i j hij
    exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular _ f hij
  · ext i j
    have h := orthonormal_iff_ite.1 e.orthonormal i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← h, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_comm]; rfl
  · intro r i
    have := PiLp.norm_apply_le (e i) r
    rw [e.orthonormal.1 i] at this
    exact this

theorem qr_b (x k b : Matrix (Fin N) (Fin N) ℂ) (h : x = k * b) (hk : kᴴ * k = 1) : b = kᴴ * x := by
  rw [h, ← Matrix.mul_assoc, hk, Matrix.one_mul]

theorem det_unitary (k : Matrix (Fin N) (Fin N) ℂ) (hk : kᴴ * k = 1) : ‖k.det‖ = 1 := by
  have h := congrArg Matrix.det hk
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h
  have h2 : ‖k.det‖ ^ 2 = 1 := by
    have := congrArg norm h
    rw [norm_mul, norm_star, norm_one] at this
    rw [sq]; exact this
  have h3 : 0 ≤ ‖k.det‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖k.det‖ - 1), sq_nonneg (‖k.det‖ + 1)]

def S (x : Matrix (Fin N) (Fin N) ℂ) : ℝ := ∑ a, ∑ b, ‖x a b‖

theorem S_nonneg (x : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ S x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem le_S (x : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) : ‖x i j‖ ≤ S x :=
  (Finset.single_le_sum (f := fun b => ‖x i b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖x a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ i))

theorem S_mul (x y : Matrix (Fin N) (Fin N) ℂ) : S (x * y) ≤ S x * S y := by
  unfold S
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  calc ∑ c, ‖(x * y) a c‖ ≤ ∑ c, ∑ l, ‖x a l‖ * ‖y l c‖ := Finset.sum_le_sum fun c _ => by
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => norm_mul _ _))
    _ = ∑ l, ‖x a l‖ * ∑ c, ‖y l c‖ := by rw [Finset.sum_comm]; simp [Finset.mul_sum]
    _ ≤ ∑ l, ‖x a l‖ * ∑ l', ∑ c, ‖y l' c‖ := Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun l' => ∑ c, ‖y l' c‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ l)) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

theorem S_le (x : Matrix (Fin N) (Fin N) ℂ) (R : ℝ) (h : ∀ i j, ‖x i j‖ ≤ R) : S x ≤ N * N * R := by
  unfold S
  calc ∑ a, ∑ b, ‖x a b‖ ≤ ∑ _a : Fin N, ∑ _b : Fin N, R := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h a b
    _ = N * N * R := by simp; ring

theorem qr_diag (x k b : Matrix (Fin N) (Fin N) ℂ) (h : x = k * b) (hk : kᴴ * k = 1)
    (hk1 : ∀ i j, ‖k i j‖ ≤ 1) (i : Fin N) : ‖b i i‖ ≤ S x := by
  rw [qr_b x k b h hk, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ r, ‖kᴴ i r * x r i‖ ≤ ∑ r, ‖x r i‖ := Finset.sum_le_sum fun r _ => by
        rw [norm_mul, Matrix.conjTranspose_apply, norm_star]
        exact mul_le_of_le_one_left (norm_nonneg _) (hk1 r i)
    _ ≤ S x := by
        unfold S; rw [Finset.sum_comm]
        exact Finset.single_le_sum (f := fun b => ∑ a, ‖x a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.mem_univ i)

theorem qr_diag_inv (x y k b : Matrix (Fin N) (Fin N) ℂ) (hy : y * x = 1) (h : x = k * b)
    (hb : b.BlockTriangular id) (hk1 : ∀ i j, ‖k i j‖ ≤ 1) (i : Fin N) :
    b i i ≠ 0 ∧ ‖(b i i)⁻¹‖ ≤ S y := by
  have hc : (y * k) * b = 1 := by rw [Matrix.mul_assoc, ← h, hy]
  let _i : Invertible b := invertibleOfLeftInverse _ _ hc
  have hinv : b⁻¹ = y * k := (Matrix.inv_eq_left_inv hc)
  have ht : (y * k).BlockTriangular id := hinv ▸ Matrix.blockTriangular_inv_of_blockTriangular hb
  have hii : (y * k) i i * b i i = 1 := by
    have := congrFun (congrFun hc i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single i] at this
    · exact this
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hl | hl
      · rw [ht hl, zero_mul]
      · rw [hb hl, mul_zero]
    · simp
  have hb0 : b i i ≠ 0 := right_ne_zero_of_mul_eq_one hii
  refine ⟨hb0, ?_⟩
  rw [inv_eq_of_mul_eq_one_left hii, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ => ?_).trans (?_ : ∑ r, ‖y i r‖ ≤ S y))
  · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hk1 r i)
  · exact Finset.single_le_sum (f := fun a => ∑ b, ‖y a b‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)

theorem poly_bdd {σ : Type} (P : MvPolynomial σ ℂ) :
    ∃ C : ℝ, ∀ x : σ → ℂ, (∀ p, ‖x p‖ ≤ 1) → ‖MvPolynomial.eval x P‖ ≤ C := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨‖a‖, fun x _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨C1, h1⟩ := hp; obtain ⟨C2, h2⟩ := hq
    exact ⟨C1 + C2, fun x hx => by rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (h1 x hx) (h2 x hx))⟩
  | mul_X p i hp =>
    obtain ⟨C1, h1⟩ := hp
    refine ⟨C1, fun x hx => ?_⟩
    rw [map_mul, MvPolynomial.eval_X, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hx i)).trans (h1 x hx)

end ArtinGaloisProofs.z6pol
