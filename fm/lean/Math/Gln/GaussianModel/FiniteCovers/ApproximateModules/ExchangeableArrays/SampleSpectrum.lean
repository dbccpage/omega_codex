import Mathlib

noncomputable section
namespace FiniteCoverTheory.ApproximateModules.Arrays
open Finset Function Metric
open scoped BigOperators RealInnerProductSpace

variable {α β T : Type} {n : ℕ}

abbrev Arr := ℕ → ℕ → Bool

def res (f : α → β) (ω : β → β → T) (i k : α) : T := ω (f i) (f k)

def edge (ω : α → α → Bool) (i k : α) : ℝ := if ω i k && ω k i then 1 else 0

@[simp] theorem edge_res (f : α → β) (ω i k) : edge (res f ω) i k = edge ω (f i) (f k) := rfl
theorem edge_comm (ω : α → α → Bool) (i k) : edge ω i k = edge ω k i := by simp [edge, and_comm]
theorem abs_edge (ω : α → α → Bool) (i k) : |edge ω i k| ≤ 1 := by unfold edge; split <;> simp

theorem abs_mul_le_left {x y : ℝ} (h : |y| ≤ 1) : |x * y| ≤ |x| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h

@[fun_prop] theorem continuous_res [TopologicalSpace T] (f : α → β) : Continuous (res (T := T) f) := by unfold res; fun_prop
@[fun_prop] theorem measurable_res [MeasurableSpace T] (f : α → β) : Measurable (res (T := T) f) := by unfold res; fun_prop

@[fun_prop] theorem continuous_edge (i k : α) : Continuous (edge · i k) :=
  (continuous_of_discreteTopology (f := fun p : Bool × Bool => if p.1 && p.2 then (1 : ℝ) else 0)).comp
    (f := fun ω : α → α → Bool => (ω i k, ω k i)) (by fun_prop)

structure Eigen (σ : Fin n → Fin n → Bool) where
  val : Fin n → ℝ
  vec : Fin n → Fin n → ℝ
  orth (l m) : 𝔼 a, vec l a * vec m a = if l = m then 1 else 0
  complete (x : Fin n → ℝ) (a) : ∑ l, (𝔼 b, x b * vec l b) * vec l a = x a
  eq (l a) : 𝔼 b, edge σ a b * vec l b = val l * vec l a

theorem nonempty_eigen [NeZero n] (σ : Fin n → Fin n → Bool) : Nonempty (Eigen σ) := by
  have h : (Matrix.of (edge σ)).IsHermitian := by ext; simp [edge_comm]
  have z : (n : ℝ) ≠ 0 := NeZero.ne _
  have q : √n * √n = n := by simp
  have e (x y : Fin n → ℝ) : 𝔼 a, x a * (√n * y a) = √n / n * ∑ a, x a * y a := by
    simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fin, sum_div, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  refine ⟨fun l => h.eigenvalues l / n, fun l a => √n * h.eigenvectorBasis l a, fun l m => ?_, fun x a => ?_, fun l a => ?_⟩
  · rw [e, ← orthonormal_iff_ite.1 h.eigenvectorBasis.orthonormal l m, PiLp.inner_apply, mul_sum]
    exact sum_congr rfl fun _ _ => by simp; grind
  · have := congr($(h.eigenvectorBasis.sum_repr' (.toLp 2 x)) a)
    simp [PiLp.inner_apply] at this
    rw [← this]; exact sum_congr rfl fun _ _ => by rw [e]; grind
  · have := congr($(h.mulVec_eigenvectorBasis l) a)
    simp [Matrix.mulVec, dotProduct] at this
    rw [e, this]; ring

theorem Eigen.expect_sq {σ : Fin n → Fin n → Bool} (e : Eigen σ) (c : Fin n → ℝ) : 𝔼 a, (∑ l, c l * e.vec l a) ^ 2 = ∑ l, c l ^ 2 := by
  simp only [sq, sum_mul_sum, expect_sum_comm, mul_mul_mul_comm (c _) (e.vec _ _), ← mul_expect, e.orth]; simp

structure Sample where
  n : ℕ
  [pos : NeZero n]
  toFun : Fin n → ℕ
  inj : Injective toFun

attribute [instance] Sample.pos
instance : CoeFun Sample fun s => Fin s.n → ℕ := ⟨Sample.toFun⟩

abbrev Vec (r : ℕ) := EuclideanSpace ℝ (Fin r)

def gram {r : ℕ} (x : ℕ → Vec r) (i k : ℕ) : ℝ := ⟪x i, x k⟫

def gramMatrices (r : ℕ) : Set (ℕ → ℕ → ℝ) := gram '' Set.univ.pi fun _ => closedBall (0 : Vec r) 1

@[fun_prop] theorem continuous_gram {r} : Continuous (gram (r := r)) := by unfold gram; fun_prop
theorem isClosed_gramMatrices (r) : IsClosed (gramMatrices r) := ((isCompact_univ_pi fun _ => isCompact_closedBall ..).image continuous_gram).isClosed

theorem mem_gramMatrices {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {P : ℕ → ℕ → ℝ} (x : ℕ → W)
    (e : ∀ i k, ⟪x i, x k⟫ = P i k) (b : ∀ i, P i i ≤ 1) : P ∈ gramMatrices (Module.finrank ℝ W) :=
  ⟨fun i => (stdOrthonormalBasis ℝ W).repr (x i), fun i _ => by simpa [← e] using b i, by ext; simp [gram, e]⟩

namespace Sample
variable (s : Sample) (p q : ℝ → ℝ) (ω : Arr) (i k : ℕ) {ε : ℝ}

def eigen : Eigen (res s ω) := (nonempty_eigen _).some

def coef (l : Fin s.n) : ℝ := 𝔼 a, edge ω i (s a) * (s.eigen ω).vec l a

def ker : ℝ := ∑ l, p ((s.eigen ω).val l) * (s.coef ω i l * s.coef ω k l)

def common : ℝ := 𝔼 a, edge ω i (s a) * edge ω k (s a)

def map {f : ℕ → ℕ} (h : Injective f) : Sample := ⟨s.n, f ∘ s, h.comp s.inj⟩

theorem ker_res {f} (h : Injective f) : s.ker p (res f ω) i k = (s.map h).ker p ω (f i) (f k) := rfl

@[fun_prop] theorem _root_.FiniteCoverTheory.ApproximateModules.Arrays.continuous_expect {X : Type} [TopologicalSpace X] {g : X → Fin n → ℝ}
    (h : ∀ a, Continuous fun x => g x a) : Continuous fun x => 𝔼 a, g x a := by
  simp only [Fintype.expect_eq_sum_div_card]; fun_prop

@[fun_prop] theorem continuous_common : Continuous (s.common · i k) := by unfold common; fun_prop

@[fun_prop] theorem continuous_ker : Continuous (s.ker p · i k) := by
  have c (g : (Fin s.n → Fin s.n → Bool) → ℝ) : Continuous fun ω : Arr => g (res s ω) := continuous_of_discreteTopology.comp (continuous_res _)
  have d i l : Continuous (s.coef · i l) := continuous_expect fun a => (continuous_edge ..).mul (c fun σ => (nonempty_eigen σ).some.vec l a)
  exact continuous_finsetSum _ fun l _ => (c fun σ => p ((nonempty_eigen σ).some.val l)).mul ((d ..).mul (d ..))

theorem coef_at (a l) : s.coef ω (s a) l = (s.eigen ω).val l * (s.eigen ω).vec l a := (s.eigen ω).eq l a

theorem sum_coef : ∑ l, s.coef ω i l * s.coef ω k l = s.common ω i k := by
  conv_lhs => enter [2, l]; rw [coef.eq_1 s ω k, mul_expect]
  rw [← expect_sum_comm]; refine expect_congr rfl fun a _ => ?_
  rw [← (s.eigen ω).complete (fun a => edge ω i (s a)) a, sum_mul]
  exact sum_congr rfl fun _ _ => by rw [coef]; ring

theorem ker_one : s.ker (fun _ => 1) ω i k = s.common ω i k := by simp [ker, sum_coef]

theorem sum_sq : ∑ l, s.coef ω i l ^ 2 ≤ 1 := by
  simp only [sq, sum_coef]
  exact expect_le univ_nonempty fun _ _ => le_of_abs_le ((abs_mul_le_left (abs_edge ..)).trans (abs_edge ..))

theorem sum_val : ∑ l, (s.eigen ω).val l ^ 2 ≤ 1 := by
  have := expect_le univ_nonempty fun a _ => s.sum_sq ω (s a)
  simpa [expect_sum_comm, coef_at, mul_pow, ← mul_expect, sq (Eigen.vec ..), Eigen.orth] using this

theorem ker_mul : s.ker (fun x => p x * x) ω i k = 𝔼 a, edge ω i (s a) * s.ker p ω (s a) k := by
  simp only [ker, mul_sum, expect_sum_comm, coef_at]
  refine sum_congr rfl fun l _ => ?_
  rw [coef.eq_1 s ω i, expect_mul, mul_expect]; exact expect_congr rfl fun _ _ => by ring

theorem ker_add : s.ker (fun x => p x + q x) ω i k = s.ker p ω i k + s.ker q ω i k := by simp [ker, add_mul, sum_add_distrib]
theorem ker_sub : s.ker (fun x => p x - q x) ω i k = s.ker p ω i k - s.ker q ω i k := by simp [ker, sub_mul]
theorem ker_smul (c : ℝ) : s.ker (fun x => c * p x) ω i k = c * s.ker p ω i k := by simp [ker, mul_sum, mul_assoc]

variable {p}

theorem abs_ker (h : ∀ x, |x| ≤ 1 → |p x| ≤ ε) : |s.ker p ω i k| ≤ ε := by
  have e0 := (abs_nonneg _).trans (h 0 (by simp))
  calc _ ≤ ∑ l, ε * ((s.coef ω i l ^ 2 + s.coef ω k l ^ 2) / 2) := (abs_sum_le_sum_abs ..).trans <| sum_le_sum fun l _ => by
        rw [abs_mul]; gcongr
        · exact h _ ((sq_le_one_iff_abs_le_one _).1 ((single_le_sum (fun l _ => sq_nonneg ((s.eigen ω).val l)) (mem_univ l)).trans (s.sum_val ω)))
        · exact abs_le.2 ⟨by nlinarith [sq_nonneg (s.coef ω i l + s.coef ω k l)], by nlinarith [sq_nonneg (s.coef ω i l - s.coef ω k l)]⟩
    _ ≤ ε := by rw [← mul_sum, ← sum_div, sum_add_distrib]; nlinarith [s.sum_sq ω i, s.sum_sq ω k]

theorem expect_ker_sq (h : ∀ x, |p x * x| ≤ ε) : 𝔼 a, 𝔼 b, s.ker p ω (s a) (s b) ^ 2 ≤ ε ^ 2 := by
  set e := s.eigen ω with d
  have (a b : Fin s.n) : s.ker p ω (s a) (s b) = ∑ l, p (e.val l) * e.val l * e.val l * e.vec l a * e.vec l b :=
    sum_congr rfl fun l _ => by simp only [coef_at, ← d]; ring
  simp only [this, e.expect_sq, expect_sum_comm, mul_pow _ (e.vec ..), ← mul_expect, sq (e.vec ..), e.orth, ite_true, mul_one]
  refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg ε) (s.sum_val ω))
  rw [mul_sum]; refine sum_le_sum fun l _ => ?_
  rw [mul_pow, ← sq_abs]; gcongr; exact h _

theorem ker_mem (e0 : 0 < ε) (p0 : ∀ x, 0 ≤ p x) (p1 : ∀ x, p x ≤ 1) (z : ∀ x, p x ≠ 0 → ε ≤ |x|) :
    ∃ r ≤ ⌊1 / ε ^ 2⌋₊, s.ker p ω ∈ gramMatrices r := by
  set e := s.eigen ω with d
  let A : Finset _ := {l | p (e.val l) ≠ 0}
  refine ⟨_, Nat.le_floor ?_, mem_gramMatrices (W := EuclideanSpace ℝ A) (fun i => .toLp 2 fun l => √(p (e.val l)) * s.coef ω i l) (fun i k => ?_)
    fun i => le_of_abs_le (s.abs_ker ω i i fun x _ => (abs_of_nonneg (p0 x)).trans_le (p1 x))⟩
  · rw [finrank_euclideanSpace, Fintype.card_coe, le_div_iff₀ (by positivity), ← nsmul_eq_mul]
    refine (card_nsmul_le_sum A (e.val · ^ 2) _ fun l m => ?_).trans ((sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans (s.sum_val ω))
    rw [← sq_abs (e.val l)]; gcongr; exact z _ (mem_filter.1 m).2
  · rw [PiLp.inner_apply, ker, ← sum_subset (subset_univ A) (by simp +contextual [A, d]), ← sum_coe_sort A]
    exact sum_congr rfl fun l _ => by simp only [Real.inner_apply, ← d]; grind [Real.mul_self_sqrt (p0 (e.val l))]

end Sample
end FiniteCoverTheory.ApproximateModules.Arrays
