import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Monogenic.Places

namespace PadicSections
namespace V

open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def IsRatFuncRegularAtZero (x a : F) : Prop :=
  ∃ p q : Polynomial k, q.eval 0 ≠ 0 ∧ Polynomial.aeval x q * a = Polynomial.aeval x p

theorem regular_of_isRatFuncRegularAtZero {x a : F} (ha : IsRatFuncRegularAtZero (k := k) x a) (V : HPlace k F)
    (hV : V.1.valuation x < 1) : V.1.valuation a ≤ 1 := by
  obtain ⟨p, q, hq, h⟩ := ha
  have hx0 : V.1.valuation (x - algebraMap k F 0) < 1 := by rw [map_zero, sub_zero]; exact hV
  have hu := valuation_aeval_eq_one_of_eval_ne_zero₄ V hx0 q hq
  have hp := valuation_aeval_le_one₄ V hV.le p
  have := congrArg V.1.valuation h
  rw [map_mul, hu, one_mul] at this
  rw [this]; exact hp

theorem isRatFuncRegularAtZero_add {x a b : F} (ha : IsRatFuncRegularAtZero (k := k) x a) (hb : IsRatFuncRegularAtZero (k := k) x b) :
    IsRatFuncRegularAtZero (k := k) x (a + b) := by
  obtain ⟨p, q, hq, h⟩ := ha
  obtain ⟨p', q', hq', h'⟩ := hb
  refine ⟨p * q' + p' * q, q * q', by simp [hq, hq'], ?_⟩
  simp only [map_mul, map_add]
  rw [← h, ← h']; ring

theorem isRatFuncRegularAtZero_mul {x a b : F} (ha : IsRatFuncRegularAtZero (k := k) x a) (hb : IsRatFuncRegularAtZero (k := k) x b) :
    IsRatFuncRegularAtZero (k := k) x (a * b) := by
  obtain ⟨p, q, hq, h⟩ := ha
  obtain ⟨p', q', hq', h'⟩ := hb
  refine ⟨p * p', q * q', by simp [hq, hq'], ?_⟩
  simp only [map_mul]
  rw [← h, ← h']; ring

theorem isRatFuncRegularAtZero_polynomial (x : F) (p : Polynomial k) :
    IsRatFuncRegularAtZero (k := k) x (Polynomial.aeval x p) :=
  ⟨p, 1, by simp, by simp⟩

theorem isRatFuncRegularAtZero_neg {x a : F} (ha : IsRatFuncRegularAtZero (k := k) x a) : IsRatFuncRegularAtZero (k := k) x (-a) := by
  obtain ⟨p, q, hq, h⟩ := ha
  exact ⟨-p, q, hq, by rw [map_neg, ← h]; ring⟩

theorem isRatFuncRegularAtZero_sub {x a b : F} (ha : IsRatFuncRegularAtZero (k := k) x a) (hb : IsRatFuncRegularAtZero (k := k) x b) :
    IsRatFuncRegularAtZero (k := k) x (a - b) := by
  rw [sub_eq_add_neg]; exact isRatFuncRegularAtZero_add ha (isRatFuncRegularAtZero_neg hb)

theorem isRatFuncRegularAtZero_zero (x : F) : IsRatFuncRegularAtZero (k := k) x 0 := ⟨0, 1, by simp, by simp⟩

theorem isRatFuncRegularAtZero_sub_value_div {x a : F} (hx : x ≠ 0) (ha : IsRatFuncRegularAtZero (k := k) x a) :
    ∃ c : k, IsRatFuncRegularAtZero (k := k) x ((a - algebraMap k F c) / x) := by
  obtain ⟨p, q, hq, h⟩ := ha
  set N : Polynomial k := Polynomial.C (q.eval 0) * p - Polynomial.C (p.eval 0) * q with hN
  have hN0 : N.eval 0 = 0 := by simp [hN]; ring
  obtain ⟨R, hR⟩ : Polynomial.X ∣ N := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact hN0
  refine ⟨p.eval 0 / q.eval 0, R, Polynomial.C (q.eval 0) * q, by simp [hq], ?_⟩
  have hNx : Polynomial.aeval x N = x * Polynomial.aeval x R := by rw [hR, map_mul, Polynomial.aeval_X]
  have hNx' : Polynomial.aeval x N = algebraMap k F (q.eval 0) * Polynomial.aeval x p -
      algebraMap k F (p.eval 0) * Polynomial.aeval x q := by
    rw [hN]; simp only [map_sub, map_mul, Polynomial.aeval_C]
  have hq0 : algebraMap k F (q.eval 0) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap k F).injective]; exact hq
  rw [map_mul, Polynomial.aeval_C]
  field_simp
  rw [map_div₀]
  field_simp
  have : Polynomial.aeval x R * x = algebraMap k F (q.eval 0) * Polynomial.aeval x p -
      algebraMap k F (p.eval 0) * Polynomial.aeval x q := by rw [← hNx', hNx, mul_comm]
  rw [← h] at this
  linear_combination (-1 : F) * this

theorem place_valuation_sum_le_one (V : HPlace k F) {ι : Type} (s : Finset ι) (f : ι → F)
    (hf : ∀ j ∈ s, V.1.valuation (f j) ≤ 1) : V.1.valuation (∑ j ∈ s, f j) ≤ 1 := by
  rw [V.1.valuation_le_one_iff]
  exact V.1.sum_mem fun j hj => (V.1.valuation_le_one_iff _).1 (hf j hj)

theorem place_valuation_mul_le_one (V : HPlace k F) {a b : F} (ha : V.1.valuation a ≤ 1)
    (hb : V.1.valuation b ≤ 1) : V.1.valuation (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' ha hb

theorem sum_order_le_natDegree_of_valuation_aeval_le (x θ : F) (Z : Finset (HPlace k F)) (t : HPlace k F → F)
    (ht : ∀ V ∈ Z, IsUnif V (t V)) (c : HPlace k F → k)
    (hc : ∀ V ∈ Z, ∀ W ∈ Z, c V = c W → V = W) (e : HPlace k F → ℕ)
    (hx : ∀ V ∈ Z, V.1.valuation x = V.1.valuation (t V) ^ e V)
    (hθ : ∀ V ∈ Z, V.1.valuation (θ - algebraMap k F (c V) - t V) ≤ V.1.valuation (t V) ^ 2)
    (p : Polynomial k) (hp : p ≠ 0)
    (hle : ∀ V ∈ Z, V.1.valuation (Polynomial.aeval θ p) ≤ V.1.valuation x) :
    ∑ V ∈ Z, e V ≤ p.natDegree := by
  classical
  have hdiv : ∀ V ∈ Z, (Polynomial.X - Polynomial.C (c V)) ^ (e V) ∣ p := by
    intro V hV
    obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp (c V)
    have hqc : q.eval (c V) ≠ 0 := fun h => hq (Polynomial.dvd_iff_isRoot.2 h)
    have htV := ht V hV
    have hvt0 : V.1.valuation (t V) ≠ 0 := Voc_unif_ne_zero V htV
    have hvt : 0 < V.1.valuation (t V) := zero_lt_iff.2 hvt0
    have hsmall : V.1.valuation (θ - algebraMap k F (c V) - t V) < V.1.valuation (t V) := by
      calc _ ≤ V.1.valuation (t V) ^ 2 := hθ V hV
        _ < V.1.valuation (t V) ^ 1 := pow_lt_pow_right_of_lt_one₀ hvt htV.1 (by norm_num)
        _ = _ := pow_one _
    have hθc : V.1.valuation (θ - algebraMap k F (c V)) = V.1.valuation (t V) := by
      have : θ - algebraMap k F (c V) = t V + (θ - algebraMap k F (c V) - t V) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left _ hsmall]
    have hq1 : V.1.valuation (Polynomial.aeval θ q) = 1 :=
      valuation_aeval_eq_one_of_eval_ne_zero₄ V (by rw [hθc]; exact htV.1) q hqc
    have hvp : V.1.valuation (Polynomial.aeval θ p) =
        V.1.valuation (t V) ^ (p.rootMultiplicity (c V)) := by
      conv_lhs => rw [hpq]
      rw [map_mul, map_pow, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        hθc, hq1, mul_one]
    have her : e V ≤ p.rootMultiplicity (c V) := by
      by_contra h
      push Not at h
      have h1 := hle V hV
      rw [hvp, hx V hV] at h1
      have h2 := pow_lt_pow_right_of_lt_one₀ hvt htV.1 h
      exact absurd h1 (not_le.2 h2)
    rw [hpq]
    exact (pow_dvd_pow _ her).trans (dvd_mul_right _ _)
  have hpair : (↑Z : Set (HPlace k F)).Pairwise
      (Function.onFun IsCoprime fun V => (Polynomial.X - Polynomial.C (c V)) ^ (e V)) := by
    intro V hV W hW hVW
    apply IsCoprime.pow
    apply Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    rw [isUnit_iff_ne_zero, sub_ne_zero]
    exact fun h => hVW (hc V hV W hW h)
  have hprod := Finset.prod_dvd_of_coprime hpair hdiv
  have h1 := Polynomial.natDegree_le_of_dvd hprod hp
  rw [Polynomial.natDegree_prod _ _ (fun V _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))] at h1
  simpa [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] using h1

theorem isRatFuncRegularAtZero_coeff_descent {x θ : F} (hx0 : x ≠ 0) (Z : Finset (HPlace k F))
    (hZ : ∀ V ∈ Z, V.1.valuation x < 1) (hθ : ∀ V ∈ Z, V.1.valuation θ ≤ 1) (n : ℕ)
    (hinj : ∀ p : Polynomial k, p.natDegree < n →
      (∀ V ∈ Z, V.1.valuation (Polynomial.aeval θ p) ≤ V.1.valuation x) → p = 0)
    (a : ℕ → F) (hg : ∀ V ∈ Z, V.1.valuation (∑ j ∈ Finset.range n, a j * θ ^ j) ≤ 1) :
    ∀ M : ℕ, (∀ j < n, IsRatFuncRegularAtZero (k := k) x (x ^ M * a j)) → ∀ j < n, IsRatFuncRegularAtZero (k := k) x (a j) := by
  intro M
  induction M with
  | zero => intro ha j hj; simpa using ha j hj
  | succ M ih =>
    intro ha
    apply ih
    have hc : ∀ j, ∃ c : k, j < n → IsRatFuncRegularAtZero (k := k) x ((x ^ (M + 1) * a j - algebraMap k F c) / x) := by
      intro j
      by_cases hj : j < n
      · obtain ⟨c, hc⟩ := isRatFuncRegularAtZero_sub_value_div hx0 (ha j hj); exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h => absurd h hj⟩
    choose c hc using hc
    set P : Polynomial k := ∑ j ∈ Finset.range n, Polynomial.C (c j) * Polynomial.X ^ j with hP
    have hPdeg : P.degree < n := by
      rw [← Polynomial.mem_degreeLT, hP]
      refine Submodule.sum_mem _ fun j hj => ?_
      rw [Polynomial.mem_degreeLT]
      calc (Polynomial.C (c j) * Polynomial.X ^ j).degree ≤ (j : WithBot ℕ) :=
            Polynomial.degree_C_mul_X_pow_le _ _
        _ < (n : WithBot ℕ) := by exact_mod_cast Finset.mem_range.1 hj
    have hkey : Polynomial.aeval θ P = x * (x ^ M * ∑ j ∈ Finset.range n, a j * θ ^ j -
        ∑ j ∈ Finset.range n, ((x ^ (M + 1) * a j - algebraMap k F (c j)) / x) * θ ^ j) := by
      rw [hP, map_sum, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      field_simp
      ring
    have hPv : ∀ V ∈ Z, V.1.valuation (Polynomial.aeval θ P) ≤ V.1.valuation x := by
      intro V hV
      rw [hkey, map_mul]
      have hr : V.1.valuation (x ^ M * ∑ j ∈ Finset.range n, a j * θ ^ j -
          ∑ j ∈ Finset.range n, ((x ^ (M + 1) * a j - algebraMap k F (c j)) / x) * θ ^ j) ≤ 1 := by
        rw [V.1.valuation_le_one_iff]
        refine sub_mem ?_ ?_
        · refine mul_mem (pow_mem ((V.1.valuation_le_one_iff _).1 (hZ V hV).le) _) ?_
          exact (V.1.valuation_le_one_iff _).1 (hg V hV)
        · refine sum_mem fun j hj => mul_mem ?_ (pow_mem ((V.1.valuation_le_one_iff _).1 (hθ V hV)) _)
          exact (V.1.valuation_le_one_iff _).1 (regular_of_isRatFuncRegularAtZero (hc j (Finset.mem_range.1 hj)) V (hZ V hV))
      calc V.1.valuation x * _ ≤ V.1.valuation x * 1 := by gcongr
        _ = V.1.valuation x := mul_one _
    have hP0 : P = 0 := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · rw [hP, hn, Finset.sum_range_zero]
      · apply hinj P _ hPv
        by_cases hP0 : P = 0
        · rw [hP0, Polynomial.natDegree_zero]; exact hn
        · exact (Polynomial.natDegree_lt_iff_degree_lt hP0).2 hPdeg
    intro j hj
    have hcj : c j = 0 := by
      have := congrArg (fun p => Polynomial.coeff p j) hP0
      simp only [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_zero] at this
      rw [Finset.sum_eq_single j] at this
      · simpa using this
      · intro i _ hi; simp [Ne.symm hi]
      · intro h; exact absurd (Finset.mem_range.2 hj) h
    have := hc j hj
    rw [hcj, map_zero, sub_zero, pow_succ, mul_assoc, mul_div_assoc, mul_comm x, mul_div_assoc,
      div_self hx0, mul_one] at this
    exact this

theorem exists_pow_mul_regular_at_zero {x : F} (hxt : Transcendental k x) (a : F)
    (ha : a ∈ IntermediateField.adjoin k {x}) : ∃ M : ℕ, IsRatFuncRegularAtZero (k := k) x (x ^ M * a) := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k a).1 ha
  by_cases hs : Polynomial.aeval x s = 0
  · refine ⟨0, ?_⟩
    rw [hs, div_zero, mul_zero]; exact isRatFuncRegularAtZero_zero x
  have hs0 : s ≠ 0 := by rintro rfl; exact hs (map_zero _)
  obtain ⟨s', hss', hs'⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd s hs0 0
  have hs'0 : s'.eval 0 ≠ 0 := fun h => hs' (Polynomial.dvd_iff_isRoot.2 h)
  refine ⟨s.rootMultiplicity 0, r, s', hs'0, ?_⟩
  have hsx : Polynomial.aeval x s = x ^ (s.rootMultiplicity 0) * Polynomial.aeval x s' := by
    conv_lhs => rw [hss']
    simp
  rw [hsx] at hs ⊢
  have h2 : Polynomial.aeval x s' * x ^ (s.rootMultiplicity 0) ≠ 0 := by rw [mul_comm]; exact hs
  field_simp
  exact mul_div_cancel_left₀ _ h2

end V
end PadicSections
