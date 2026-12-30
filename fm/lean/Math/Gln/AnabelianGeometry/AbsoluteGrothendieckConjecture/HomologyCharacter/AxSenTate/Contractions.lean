import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Group.Ultra

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm
variable {K : Type} [NormedField K] [IsUltrametricDist K] {p : ℕ}

theorem adm_add_le {x y : K} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem adm_sub_le {x y : K} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact adm_add_le hx (by rwa [norm_neg])

theorem adm_add_lt {x y : K} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x + y‖ < r :=
  (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)

theorem adm_sub_lt {x y : K} {r : ℝ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x - y‖ < r := by
  rw [sub_eq_add_neg]
  exact adm_add_lt hx (by rwa [norm_neg])

theorem adm_sum_le {f : ℕ → K} {r : ℝ} (hr : 0 ≤ r) (hf : ∀ i : ℕ, ‖f i‖ ≤ r) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, f i‖ ≤ r := by
  induction n with
  | zero => simpa using hr
  | succ n ih => rw [Finset.sum_range_succ]; exact adm_add_le ih (hf n)

variable (K) in
def adm_Con : Subring (Module.End ℤ K) where
  carrier := {s | ∀ x : K, ‖s x‖ ≤ ‖x‖}
  mul_mem' := fun {a b} ha hb x => (ha (b x)).trans (hb x)
  one_mem' := fun _ => le_rfl
  add_mem' := fun {a b} ha hb x => adm_add_le (ha x) (hb x)
  zero_mem' := fun x => by simp
  neg_mem' := fun {a} ha x => by simpa using ha x

theorem adm_frob (hp : p.Prime) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) (t : Module.End ℤ K)
    (ht : ∀ x : K, ‖t x‖ ≤ ‖x‖) (j : ℕ) (x : K) :
    ‖((t + 1) ^ p ^ j) x - x - (t ^ p ^ j) x‖ ≤ (p : ℝ)⁻¹ * ‖x‖ := by
  obtain ⟨r, hr⟩ := (Commute.one_right (⟨t, ht⟩ : adm_Con K)).exists_add_pow_prime_pow_eq hp j
  have h1 := congrArg (fun s : adm_Con K => (s : Module.End ℤ K) x) hr
  have h2 : ((t + 1) ^ p ^ j) x = (t ^ p ^ j) x + x + (p : K) * t ((r : Module.End ℤ K) x) := by
    simpa [Module.End.mul_apply, Module.End.natCast_apply] using h1
  have h3 : ((t + 1) ^ p ^ j) x - x - (t ^ p ^ j) x = (p : K) * t ((r : Module.End ℤ K) x) := by
    rw [h2]; ring
  rw [h3, norm_mul, hpK]
  exact mul_le_mul_of_nonneg_left ((ht _).trans (r.2 x)) (by positivity)

theorem adm_root_lt (hp : p.Prime) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) {z : K} (hz : ‖z‖ = 1) (j : ℕ)
    (h : ‖z ^ p ^ j - 1‖ < 1) : ‖z - 1‖ < 1 := by
  have h0 : ‖z - 1‖ ≤ 1 := adm_sub_le hz.le (by simp)
  have h1 := adm_frob hp hpK (LinearMap.mulLeft ℤ (z - 1)) (fun x => by
    rw [LinearMap.mulLeft_apply, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h0) j 1
  have h2 : LinearMap.mulLeft ℤ (z - 1) + (1 : Module.End ℤ K) = LinearMap.mulLeft ℤ z := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.add_apply, LinearMap.mulLeft_apply, Module.End.one_apply]
    ring
  rw [h2, LinearMap.pow_mulLeft, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply,
    LinearMap.mulLeft_apply, mul_one, mul_one, norm_one, mul_one] at h1
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have h3 := adm_sub_lt h (h1.trans_lt hp1)
  rw [sub_sub_cancel, norm_pow] at h3
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero j hp.ne_zero)).1 h3

theorem adm_prod_lt {f : ℕ → K} {z : K} (hz : ‖z‖ = 1) (hf1 : ∀ i : ℕ, ‖f i‖ = 1)
    (hf : ∀ i : ℕ, ‖f i - z‖ < 1) (n : ℕ) : ‖∏ i ∈ Finset.range n, f i - z ^ n‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ∏ i ∈ Finset.range (n + 1), f i - z ^ (n + 1) =
        (∏ i ∈ Finset.range n, f i - z ^ n) * f n + z ^ n * (f n - z) := by
      rw [Finset.prod_range_succ]; ring
    rw [e]
    refine adm_add_lt ?_ ?_
    · rw [norm_mul, hf1, mul_one]; exact ih
    · rw [norm_mul, norm_pow, hz, one_pow, one_mul]; exact hf n

end AbsoluteGrothendieck.CharacterOnH2FromWeights.Adm
