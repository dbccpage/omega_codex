import Gln.ForMathlib.Compatibility02.Lemmas

open Real
open scoped NNReal

namespace Valuation

variable (K : Type*) {S : Type*} [CommRing K] [CommRing S] [Algebra K S] (v : Valuation S ℝ≥0)
  [v.IsTrivialOn K]

def ball (c : ℝ) : Submodule K S where
  carrier := {y | v y ≤ exp c}
  zero_mem' := by simpa using exp_nonneg c
  add_mem' hx hy := (NNReal.coe_le_coe.2 (v.map_add _ _)).trans (max_le hx hy)
  smul_mem' a y hy := by
    rw [Set.mem_ofPred, Algebra.smul_def, map_mul, NNReal.coe_mul]
    exact (mul_le_of_le_one_left (v y).2 (IsTrivialOn.valuation_algebraMap_le_one v a)).trans hy

variable {K v} {c c' : ℝ} {a y : S}

theorem mem_ball : y ∈ v.ball K c ↔ v y ≤ exp c := Iff.rfl

theorem ball_mono : Monotone (v.ball K) := fun _ _ le _ hy ↦ hy.trans (exp_le_exp.2 le)

instance : SetLike.GradedMonoid (v.ball K) where
  one_mem := by simp [mem_ball]
  mul_mem c c' x y hx hy := by
    rw [mem_ball, map_mul, NNReal.coe_mul, exp_add]
    exact mul_le_mul hx hy (v y).2 (exp_nonneg c)

theorem mul_mem_ball (ha : a ∈ v.ball K c) (hy : y ∈ v.ball K c') : a * y ∈ v.ball K (c + c') :=
  SetLike.mul_mem_graded ha hy

theorem pow_mem_ball (hy : y ∈ v.ball K c) (m : ℕ) : y ^ m ∈ v.ball K (m * c) :=
  nsmul_eq_mul m c ▸ SetLike.pow_mem_graded m hy

theorem mem_ball_of_map_eq_zero (hy : v y = 0) : y ∈ v.ball K c := by
    simp [mem_ball, hy, exp_nonneg]

theorem mem_ball_log (y : S) : y ∈ v.ball K (log (v y)) := le_exp_log _

theorem log_le_of_mem_ball (ha : v a ≠ 0) (mem : a ∈ v.ball K c) : log (v a) ≤ c :=
  (log_le_iff_le_exp (by positivity)).2 mem

theorem exp_le_of_forall_mem_ball {b : ℝ} (le : ∀ c, y ∈ v.ball K c → b ≤ c) : exp b ≤ v y := by
  have ne : v y ≠ 0 := fun zero ↦ by linarith [le (b - 1) (mem_ball_of_map_eq_zero zero)]
  exact (le_log_iff_exp_le (by positivity)).1 (le _ (mem_ball_log y))

theorem mem_ball_sub_log_of_mul_mem (ha : v a ≠ 0) (mem : a * y ∈ v.ball K c) :
    y ∈ v.ball K (c - log (v a)) := by
  rwa [mem_ball, exp_sub, exp_log (by positivity), le_div_iff₀' (by positivity),
    ← NNReal.coe_mul, ← map_mul]

theorem mem_ball_of_pow_mem {m : ℕ} (hm : m ≠ 0) (mem : y ^ m ∈ v.ball K (m * c)) :
    y ∈ v.ball K c := by
  rwa [mem_ball, map_pow, NNReal.coe_pow, exp_nat_mul,
    pow_le_pow_iff_left₀ (NNReal.coe_nonneg _) (exp_nonneg c) hm] at mem

theorem add_pow_mul_mem_ball {a' : S} {m : ℕ} (ha : a ^ m * y ∈ v.ball K c)
    (ha' : a' ^ m * y ∈ v.ball K c) :
    (a + a') ^ m * y ∈ v.ball K c := by
  rw [mem_ball, map_mul, map_pow] at ha ha' ⊢
  obtain le | le := v.map_add' a a'
  · grw [le, ha]
  · grw [le, ha']

open MvPolynomial in
theorem le_one_of_aeval_mul_mem {K : Type*} [Field K] [Algebra K S] [v.IsTrivialOn K]
    {h : MvPolynomial Unit K} (ne_zero : h ≠ 0) {u : S}
    (product : aeval (fun _ ↦ u) h * u ∈ v.ball K 0) : v u ≤ 1 := by
  by_contra! pole
  let P := uniqueAlgEquiv K Unit h
  have value : v (P.aeval u) = v u ^ P.natDegree :=
    Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X u pole
      (EmbeddingLike.map_ne_zero_iff.2 ne_zero)
  rw [Polynomial.aeval_def, eval₂_const_uniqueAlgEquiv, ← aeval_def] at value
  rw [mem_ball, map_mul, value, ← pow_succ, exp_zero] at product
  exact (one_lt_pow₀ pole P.natDegree.succ_ne_zero).not_ge product

instance comap_isTrivialOn {S' : Type*} [CommRing S'] [Algebra K S'] (f : S' →ₐ[K] S) :
    (v.comap (f : S' →+* S)).IsTrivialOn K :=
  ⟨fun a ha ↦ by simpa using IsTrivialOn.eq_one (v := v) a ha⟩

end Valuation
