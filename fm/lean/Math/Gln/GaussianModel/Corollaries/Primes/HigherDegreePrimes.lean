import Gln.GaussianModel.Corollaries.Basic
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.PrimesErrorTerm

namespace ModelCorollaries.Primes

open Filter Finset Asymptotics LanglandsGroupTheory ModelCorollaries.Statement GaussianFoundations.SlidingFunctions.Consequences
open GaussianFoundations.Ideles (Place pnorm finite_pnorm_le one_lt_pnorm)
open Maass.Legs (primesAbove)

variable {E : Type} [Field E] [NumberField E] {b : Place E → ℂ} {B : ℝ}

variable (E) in
noncomputable def small (m : ℕ) : Finset (Place E) := (finite_pnorm_le E m).toFinset

@[simp] theorem mem_small {m v} : v ∈ small E m ↔ pnorm v ≤ m := by simp [small]

theorem higher_le (le : ∀ p, ∑ v ∈ primesAbove E p, ‖b v‖ ≤ B) (m : ℕ) : ∑ v ∈ small E m with ¬(pnorm v).Prime, ‖b v‖ ≤ √m * B := by
  classical
  choose p mem using Maass.Legs.exists_mem_primesAbove (F := E)
  have pos : 0 ≤ B := (le default).trans' (by positivity)
  rw [← sum_fiberwise_of_maps_to (g := fun v => (p v).1) (t := Ioc 0 m.sqrt) fun v k => ?_]
  · refine (sum_le_card_nsmul _ _ B fun q _ => ?_).trans (by simp only [Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]; grw [Real.nat_sqrt_le_real_sqrt])
    by_cases prime : q.Prime
    · refine (le ⟨q, prime⟩).trans' (sum_le_sum_of_subset_of_nonneg (fun v k => ?_) (by simp))
      obtain rfl := (mem_filter.1 k).2
      exact mem v
    · rwa [filter_false_of_mem fun v _ (e : _ = q) => prime (e ▸ (p v).2)]
  obtain ⟨l, no⟩ : pnorm v ≤ m ∧ ¬(pnorm v).Prime := by simpa using k
  rw [pnorm_eq_pow (mem v)] at l no
  have : primeDegree v ≠ 1 := fun e => no (by simpa [e] using (p v).2)
  have := primeDegree_pos v
  exact mem_Ioc.2 ⟨(p v).2.pos, Nat.le_sqrt'.2 (l.trans' (Nat.pow_le_pow_right (p v).2.pos (by omega)))⟩

theorem hasSharpMean_of_formula {a d r z} (o : GaussianFoundations.Zeros.Zeta.Obeys a d r z) (le : ∀ p, ∑ v ∈ primesAbove E p, ‖b v‖ ≤ B)
    (e : ∀ᶠ p : Nat.Primes in cofinite, a (Real.log p) = ∑ v ∈ primesAbove E p with primeDegree v = 1, b v) : HasSharpMean b r := by
  classical
  let w v := b v * Real.log (pnorm v)
  have group (f : Place E → ℂ) m : ∑ q ∈ Ioc 0 m, ∑ v ∈ small E q with pnorm v = q, f v = ∑ v ∈ small E m, f v := by
    rw [← sum_fiberwise_of_maps_to (s := small E m) (g := pnorm) fun v k => mem_Ioc.2 ⟨one_pos.trans (one_lt_pnorm v), mem_small.1 k⟩]
    exact sum_congr rfl fun q k => sum_congr (by ext; simp at k ⊢; omega) fun _ _ => rfl
  have first := sum_primes o (c := fun q => ∑ v ∈ small E q with pnorm v = q, if (pnorm v).Prime then w v else 0) <| by
    filter_upwards [GaussianFoundations.Integers.eventually_prime e] with p e
    split_ifs with prime
    swap; exact sum_eq_zero (by simp +contextual [prime])
    rw [e prime, mul_sum]
    refine (sum_congr rfl fun v k => by simp [w, (mem_filter.1 k).2, prime, mul_comm]).trans (sum_congr (ext fun v => ?_) fun _ _ => rfl)
    have one (k : v ∈ primesAbove E ⟨p, prime⟩) : primeDegree v = 1 ↔ pnorm v = p := by rw [pnorm_eq_pow k, prime.pow_eq_iff]; simp
    simp only [mem_filter, mem_small]
    exact ⟨fun h => have k := Maass.Legs.mem_primesAbove_of_eq (p := ⟨p, prime⟩) h.2; ⟨k, (one k).2 h.2⟩, fun h => by simp [(one h.1).1 h.2]⟩
  have rest : (fun m : ℕ => ∑ v ∈ small E m with ¬(pnorm v).Prime, w v) =O[atTop] fun m => error m := by
    refine .of_bound B ?_
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with m (l : 1 ≤ Real.log m)
    have pos : 0 ≤ B := (le default).trans' (by positivity)
    calc _ ≤ ∑ v ∈ small E m with ¬(pnorm v).Prime, ‖b v‖ * Real.log m := norm_sum_le_of_le _ fun v k => by
          have := one_lt_pnorm v
          rw [norm_mul, Complex.norm_of_nonneg (Real.log_natCast_nonneg _)]
          gcongr; exact mem_small.1 (mem_filter.1 k).1
      _ ≤ √m * B * Real.log m ^ 2 := by rw [← sum_mul]; gcongr; exacts [higher_le le m, le_self_pow₀ l two_ne_zero]
      _ = _ := by rw [error, Real.norm_of_nonneg (by positivity)]; ring
  have all := sum_rpow (r := r) (c := fun q => ∑ v ∈ small E q with pnorm v = q, w v) le_rfl <| (first.add rest).congr_left fun m => by
    rw [group, group, ← sum_filter, sub_add_eq_add_sub, sum_filter_add_sum_filter_not]
  refine all.congr' ((eventually_ge_atTop 0).mono fun x l => ?_) (by simp [error])
  have : primesNormLe E x = small E ⌊x⌋₊ := Set.ext fun v => (mem_small.trans (Nat.le_floor_iff l)).symm
  simp only [Real.rpow_zero, Complex.ofReal_one, one_mul, group, this, finsum_mem_coe_finset, zero_add, Real.rpow_one, div_one]; rfl

end ModelCorollaries.Primes
