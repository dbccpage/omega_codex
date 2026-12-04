import MUBFullBridge.QuaternionicBridge
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Fixed-point complex matrix checks for the compact circle witness.
Entries are signed integer pairs in row-major order. The scale for a product is
the product of the input scales. Every right-inverse identity is tested on the
full square residual; every kernel identity uses all entries of the rectangular product. -/

namespace MUBFullBridge.WitnessMatrixBounds

open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexConjugate
open WithLp

abbrev Entry := Int × Int
abbrev Grid (m n : Nat) := Matrix (Fin m) (Fin n) Entry

def cMul (a b : Entry) : Entry :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def adj {m n : Nat} (a : Grid m n) : Grid n m :=
  fun i j => ((a j i).1, -(a j i).2)

def product {m k n : Nat} (a : Grid m k) (b : Grid k n) : Grid m n :=
  fun i j => ∑ t, cMul (a i t) (b t j)

def diag (m : Nat) (d : Int) : Grid m m :=
  fun i j => if i = j then (d,0) else (0,0)

def energy {m n : Nat} (a : Grid m n) : Int :=
  ∑ i, ∑ j, ((a i j).1 ^ 2 + (a i j).2 ^ 2)

/-- Integer caps use the common `1/s` grid, even when testing the
`1/s²` residual of a matrix product. -/
def kernelCheck {m k n : Nat} (s cap : Nat) (a : Grid m k) (w : Grid k n) : Bool :=
  decide (energy (product a w) ≤ ((s : Int) * cap)^2)

def inverseCheck {m k : Nat} (s cap : Nat) (a : Grid m k) (p : Grid k m) : Bool :=
  decide (energy (product a p - diag m ((s : Int)^2)) ≤ ((s : Int) * cap)^2)

def gramCheck {m k : Nat} (s cap : Nat) (w : Grid k m) : Bool :=
  inverseCheck s cap (adj w) w

noncomputable section

def point (a : Entry) : ℂ := ⟨(a.1 : ℝ), (a.2 : ℝ)⟩

def eval {m n : Nat} (s : Nat) (a : Grid m n) : Matrix (Fin m) (Fin n) ℂ :=
  fun i j => point (a i j) / s

private theorem point_mul (a b : Entry) : point (cMul a b) = point a * point b := by
  apply Complex.ext <;> simp [point, cMul, Complex.mul_re, Complex.mul_im]

private theorem point_sum {n : Nat} (x : Fin n → Entry) : point (∑ i, x i) = ∑ i, point (x i) := by
  have ha : (∑ i, x i).1 = ∑ i,(x i).1 := map_sum (AddMonoidHom.fst ℤ ℤ) x Finset.univ
  have hb : (∑ i, x i).2 = ∑ i,(x i).2 := map_sum (AddMonoidHom.snd ℤ ℤ) x Finset.univ
  apply Complex.ext <;> simp [point, Complex.re_sum, Complex.im_sum, ha, hb]

private theorem point_sub (a b : Entry) : point (a-b) = point a - point b := by
  apply Complex.ext <;> simp [point]

theorem eval_sub {m n : Nat} (s : Nat) (a b : Grid m n) :
    eval s (a-b) = eval s a - eval s b := by
  ext i j
  change point (a i j - b i j) / _ = _ - _
  rw [point_sub, sub_div]
  rfl

theorem eval_product {m k n : Nat} (s : Nat) (a : Grid m k) (b : Grid k n) :
    eval (s*s) (product a b) = eval s a * eval s b := by
  ext i j
  simp only [eval, product, point_sum, point_mul, Matrix.mul_apply, Nat.cast_mul,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  exact (div_mul_div_comm ..).symm

theorem eval_adj {m n : Nat} (s : Nat) (a : Grid m n) : eval s (adj a) = (eval s a)ᴴ := by
  ext i j
  simp only [eval, adj, Matrix.conjTranspose_apply, Complex.star_def, map_div₀, map_natCast]
  congr 1
  apply Complex.ext <;> simp [point]

theorem eval_diag (m s : Nat) (hs : 0 < s) :
    eval (s*s) (diag m ((s : Int)^2)) = 1 := by
  ext i j
  by_cases hij : i=j
  · subst j
    have h : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    simp [eval, diag, point, Complex.mk_eq_add_mul_I, pow_two, h]
  · simp [eval, diag, point, Complex.mk_eq_add_mul_I, hij]

theorem energy_eval {m n : Nat} (s : Nat) (a : Grid m n) :
    (∑ i, ∑ j, ‖eval s a i j‖ ^ 2) = (energy a : ℝ) / (s : ℝ)^2 := by
  simp only [eval, energy, Int.cast_sum, Int.cast_add, Int.cast_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [norm_div, div_pow, Complex.sq_norm, Complex.norm_natCast, Complex.normSq_apply]
  dsimp only [point]
  ring

/-- For any matrix with total squared entry cost at most `cap²`, its Euclidean
operator norm is at most `cap`; the comparison ranges over all input vectors. -/
theorem op_le_of_energy {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (a : Matrix I J ℂ) {cap : ℝ} (hcap : 0 ≤ cap)
    (h : ∑ i, ∑ j, ‖a i j‖^2 ≤ cap^2) : ‖a‖ ≤ cap := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hcap
  intro x
  change ‖Matrix.toEuclideanLin a x‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hcap (norm_nonneg _))).mp
  rw [EuclideanSpace.norm_sq_eq, mul_pow]
  calc
    _ ≤ (∑ i, ∑ j, ‖a i j‖^2) * ‖x‖^2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      change ‖∑ j, a i j * x j‖^2 ≤ _
      calc
        _ ≤ (∑ j, ‖a i j‖ * ‖x j‖)^2 := by
          gcongr
          simpa only [norm_mul] using norm_sum_le Finset.univ (fun j => a i j * x j)
        _ ≤ _ := by
          simpa only [EuclideanSpace.norm_sq_eq] using
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖a i j‖) (fun j => ‖x j‖)
    _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg _)

theorem grid_op_le {m n : Nat} (a : Grid m n) {den num : Nat} (hd : 0 < den)
    (h : energy a ≤ (num : Int)^2) : ‖eval den a‖ ≤ (num : ℝ)/den := by
  apply op_le_of_energy _ (by positivity)
  rw [energy_eval, div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast h

theorem kernelCheck_sound {m k n : Nat} {s cap : Nat} (hs : 0 < s)
    {a : Grid m k} {w : Grid k n} (h : kernelCheck s cap a w = true) :
    ‖eval s a * eval s w‖ ≤ (cap : ℝ)/s := by
  have h' : energy (product a w) ≤ ((s*cap : Nat) : Int)^2 := by simpa [kernelCheck] using h
  have result := grid_op_le _ (den := s*s) (mul_pos hs hs) h'
  rw [eval_product] at result
  convert result using 1
  push_cast
  field_simp

theorem inverseCheck_sound {m k : Nat} {s cap : Nat} (hs : 0 < s)
    {a : Grid m k} {p : Grid k m} (h : inverseCheck s cap a p = true) :
    ‖eval s a * eval s p - 1‖ ≤ (cap : ℝ)/s := by
  have h' : energy (product a p - diag m ((s : Int)^2)) ≤ ((s*cap : Nat) : Int)^2 := by
    simpa [inverseCheck] using h
  have result := grid_op_le _ (den := s*s) (mul_pos hs hs) h'
  rw [eval_sub, eval_product, eval_diag _ _ hs] at result
  convert result using 1
  push_cast
  field_simp

theorem gramCheck_sound {m n : Nat} {s cap : Nat} (hs : 0 < s) {w : Grid m n}
    (h : gramCheck s cap w = true) : ‖(eval s w)ᴴ * eval s w - 1‖ ≤ (cap : ℝ)/s := by
  simpa only [eval_adj] using inverseCheck_sound hs h

/-- The task is to correct a proposed kernel basis using a measured right inverse.
The comparison is at identical input vectors. The cost is operator distance.
The same calculation applies to both the bra stage and the selected measurement stage. -/
theorem correct_measured_kernel {m n k : Nat} (a a₀ : Matrix (Fin m) (Fin n) ℂ)
    (p : Matrix (Fin n) (Fin m) ℂ) (w : Matrix (Fin n) (Fin k) ℂ)
    {delta pinv wnorm ap aw eta err : ℝ}
    (hd : ‖a-a₀‖ ≤ delta) (hp : ‖p‖ ≤ pinv) (hw : ‖w‖ ≤ wnorm)
    (hAP : ‖a₀*p - 1‖ ≤ ap) (hAW : ‖a₀*w‖ ≤ aw)
    (heta : ap + delta*pinv ≤ eta) (heta1 : eta < 1)
    (herr : pinv * (aw + delta*wnorm) / (1-eta) ≤ err) :
    Function.Surjective (Matrix.toEuclideanLin a) ∧
      ∃ T : EuclideanSpace ℂ (Fin k) →ₗ[ℂ] EuclideanSpace ℂ (Fin n),
        (∀ x, Matrix.toEuclideanLin a (T x) = 0) ∧
        (∀ x, ‖T x - Matrix.toEuclideanLin w x‖ ≤ err * ‖x‖) := by
  have hp0 := (norm_nonneg p).trans hp
  have hpertP : ‖(a-a₀)*p‖ ≤ delta*pinv :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hd hp (norm_nonneg _) ((norm_nonneg _).trans hd))
  have hpertW : ‖(a-a₀)*w‖ ≤ delta*wnorm :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hd hw (norm_nonneg _) ((norm_nonneg _).trans hd))
  have hinv : ‖a*p - 1‖ ≤ eta := by
    calc
      _ = ‖(a₀*p - 1) + (a-a₀)*p‖ := by congr 1; rw [Matrix.sub_mul]; abel
      _ ≤ _ := ((norm_add_le _ _).trans (add_le_add hAP hpertP)).trans heta
  have hker : ‖a*w‖ ≤ aw + delta*wnorm := by
    calc
      _ = ‖a₀*w + (a-a₀)*w‖ := by congr 1; rw [Matrix.sub_mul]; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hAW hpertW)
  have bound {i j : Nat} (b : Matrix (Fin i) (Fin j) ℂ) (x : EuclideanSpace ℂ (Fin j)) :
      ‖Matrix.toEuclideanLin b x‖ ≤ ‖b‖ * ‖x‖ := b.l2_opNorm_mulVec x
  have apvec (x : EuclideanSpace ℂ (Fin m)) :
      ‖Matrix.toEuclideanLin a (Matrix.toEuclideanLin p x) - x‖ ≤ eta * ‖x‖ := by
    have hx := (bound (a*p-1) x).trans (mul_le_mul_of_nonneg_right hinv (norm_nonneg x))
    simpa only [Matrix.toEuclideanLin, map_sub, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply] using hx
  have awvec (x : EuclideanSpace ℂ (Fin k)) :
      ‖Matrix.toEuclideanLin a (Matrix.toEuclideanLin w x)‖ ≤ (aw + delta*wnorm) * ‖x‖ := by
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply] using
      (bound (a*w) x).trans (mul_le_mul_of_nonneg_right hker (norm_nonneg x))
  let B := (Matrix.toEuclideanLin a).comp (Matrix.toEuclideanLin p)
  have inj : Function.Injective B := by
    intro x y hxy
    by_contra hne
    have h := apvec (x-y)
    have hz : B (x-y) = 0 := by rw [map_sub, hxy, sub_self]
    change ‖B (x-y) - (x-y)‖ ≤ _ at h
    rw [hz, zero_sub, norm_neg] at h
    have hpos := mul_pos (sub_pos.mpr heta1) (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    nlinarith only [h, hpos]
  constructor
  · intro x
    obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective inj x
    exact ⟨Matrix.toEuclideanLin p y, hy⟩
  · obtain ⟨T,hT,herrT⟩ := QuaternionicBridge.correct_kernel_from_residuals
      (Matrix.toEuclideanLin a) (Matrix.toEuclideanLin p) (Matrix.toEuclideanLin w)
      heta1 hp0 apvec awvec (fun x => (bound p x).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg x)))
    exact ⟨T,hT,fun x => (herrT x).trans (mul_le_mul_of_nonneg_right herr (norm_nonneg x))⟩

end
end MUBFullBridge.WitnessMatrixBounds
