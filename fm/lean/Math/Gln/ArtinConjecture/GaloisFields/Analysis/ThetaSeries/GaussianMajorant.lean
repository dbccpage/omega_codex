import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaSeries
set_option autoImplicit false
open Matrix Complex ArtinSoluble.Z.K Filter Topology
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ThetaWeightBound
open ArtinGalois.Z
variable {J : Type} [Fintype J] [DecidableEq J]

lemma poly_exp_bdd (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, ∀ t : ℝ, 0 ≤ t → (1 + t) ^ m * Real.exp (-c * t ^ 2) ≤ K := by
  refine ⟨(m.factorial : ℝ) / c ^ m * Real.exp (2 * c), fun t ht => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (c * (1 + t)) (by positivity) m
  rw [div_le_iff₀ (by positivity), mul_pow] at h1
  calc (1 + t) ^ m * Real.exp (-c * t ^ 2)
      ≤ (m.factorial : ℝ) / c ^ m * Real.exp (c * (1 + t)) * Real.exp (-c * t ^ 2) := by
        gcongr
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
    _ ≤ (m.factorial : ℝ) / c ^ m * Real.exp (2 * c) := by
        rw [mul_assoc, ← Real.exp_add]
        gcongr
        nlinarith [sq_nonneg (t - 1)]

def gm (k e : ℕ) (c : ℝ) (l : J → ℂ) : ℝ := (1 + ‖l‖) ^ k * Real.exp (-c * ‖l‖ ^ 2) * ‖l‖⁻¹ ^ e

lemma gm_nonneg (k e : ℕ) (c : ℝ) (l : J → ℂ) : 0 ≤ gm k e c l := by unfold gm; positivity

lemma summable_gm_lattice (Λ : Submodule ℤ (J → ℂ)) [DiscreteTopology Λ] (x : J → ℂ) (k e : ℕ)
    {c : ℝ} (hc : 0 < c) : Summable fun l : J → ℂ => if l - x ∈ Λ then gm k e c l else 0 := by
  have hinj : Function.Injective (fun z : Λ => (z : J → ℂ) + x) := fun a b h =>
    Subtype.ext (add_right_cancel h)
  rw [← hinj.summable_iff (f := fun l : J → ℂ => if l - x ∈ Λ then gm k e c l else 0)]
  · set n := Module.finrank ℤ Λ + 1 with hn
    obtain ⟨K, hK⟩ := poly_exp_bdd (k + n) hc
    refine ((ZLattice.summable_norm_sub_inv_pow Λ (n + e) (by omega) (-x)).mul_left K).of_norm_bounded_eventually ?_
    filter_upwards [(hinj.tendsto_cofinite).eventually (eventually_cofinite_ne (0 : J → ℂ))] with z hz
    have hzx : (z : J → ℂ) + x ≠ 0 := hz
    have hp : 0 < ‖(z : J → ℂ) + x‖ := norm_pos_iff.2 hzx
    simp only [Function.comp_apply, add_sub_cancel_right, SetLike.coe_mem, if_true, sub_neg_eq_add,
      Real.norm_eq_abs, abs_of_nonneg (gm_nonneg k e c _)]
    set t := ‖(z : J → ℂ) + x‖
    show (1 + t) ^ k * Real.exp (-c * t ^ 2) * t⁻¹ ^ e ≤ K * t⁻¹ ^ (n + e)
    rw [pow_add t⁻¹, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc (1 + t) ^ k * Real.exp (-c * t ^ 2) * t ^ n
        ≤ (1 + t) ^ k * Real.exp (-c * t ^ 2) * (1 + t) ^ n := by gcongr; linarith
      _ = (1 + t) ^ (k + n) * Real.exp (-c * t ^ 2) := by ring
      _ ≤ K := hK t hp.le
  · intro l hl
    rw [if_neg]
    exact fun h => hl ⟨⟨l - x, h⟩, by simp⟩

lemma eval_bound {ι : Type} [Fintype ι] (P : MvPolynomial ι ℂ) :
    ∃ (K : ℝ) (d : ℕ), 0 ≤ K ∧ ∀ v : ι → ℂ, ‖MvPolynomial.eval v P‖ ≤ K * (1 + ‖v‖) ^ d := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨‖a‖, 0, norm_nonneg _, fun v => by simp⟩
  | add p q hp hq =>
    obtain ⟨K, d, hK, hp⟩ := hp
    obtain ⟨K', d', hK', hq⟩ := hq
    refine ⟨K + K', d + d', by positivity, fun v => ?_⟩
    have h1 : 1 ≤ 1 + ‖v‖ := by simp
    rw [map_add, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((hp v).trans ?_) ((hq v).trans ?_))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) hK
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by omega)) hK'
  | mul_X p i hp =>
    obtain ⟨K, d, hK, hp⟩ := hp
    refine ⟨K, d + 1, hK, fun v => ?_⟩
    rw [map_mul, MvPolynomial.eval_X, norm_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (hp v) ((norm_le_pi_norm v i).trans (by linarith)) (norm_nonneg _) (by positivity)

lemma eval_diff {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (P : MvPolynomial ι ℂ)
    (f : E → ι → ℂ) (hf : ∀ i, Differentiable ℂ fun z => f z i) :
    Differentiable ℂ fun z => MvPolynomial.eval (f z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (hf i)

structure IsMajorantWeight (α : Frac J) (w : (J → ℂ) → ℝ) : Prop where
  nonneg : ∀ l, 0 ≤ w l
  summableWeighted : ∀ (k e : ℕ) (c : ℝ), 0 < c → Summable fun l => gm k e c l * w l
  bound : ∃ (K : ℝ) (d : ℕ), 0 ≤ K ∧ ∀ l u, ‖α l u‖ ≤ K * (1 + ‖u‖ + ‖l‖) ^ d * w l
  diff : ∀ l, Differentiable ℂ fun u => α l u

lemma exists_wt {α : Frac J} (hα : Good α) : ∃ w, IsMajorantWeight α w := by
  obtain ⟨Λ, hd, hl, n, x, P, hP⟩ := hα
  refine ⟨fun l => ∑ i, if l - x i ∈ Λ then 1 else 0, ⟨fun l => ?_, fun k e c hc => ?_, ?_, fun l => ?_⟩⟩
  · exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
  · simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
    exact summable_sum fun i _ => summable_gm_lattice Λ (x i) k e hc
  · choose K d hK hb using fun i => eval_bound (P i)
    refine ⟨∑ i, K i, ∑ i, d i, Finset.sum_nonneg fun i _ => hK i, fun l u => ?_⟩
    rw [hP, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    split_ifs
    · rw [mul_one]
      have hu := norm_nonneg u
      have hl := norm_nonneg l
      refine (hb i _).trans (mul_le_mul (Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ i)) ?_
        (by positivity) (Finset.sum_nonneg fun j _ => hK j))
      refine (pow_le_pow_left₀ (by positivity) ?_ _).trans
        (pow_le_pow_right₀ (by linarith) (Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)))
      rw [add_assoc, add_le_add_iff_left]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      cases j with
      | inl a => simpa using (norm_le_pi_norm u a).trans (le_add_of_nonneg_right hl)
      | inr a => simpa using (norm_le_pi_norm l a).trans (le_add_of_nonneg_left hu)
    · simp
  · simp only [hP]
    refine Differentiable.fun_sum fun i _ => ?_
    split_ifs
    · refine eval_diff (P i) _ fun j => ?_
      cases j with
      | inl a => simpa using (differentiable_apply a)
      | inr a => simp
    · exact differentiable_const _

end ArtinGaloisProofs.ThetaWeightBound
