import Mathlib
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.i3

theorem hasSum_pnat_log {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun m : ℕ+ => x ^ (m : ℕ) / ((m : ℕ) : ℂ)) (-Complex.log (1 - x)) := by
  have h := Complex.hasSum_taylorSeries_neg_log hx
  have h1 : HasSum (fun n : ℕ => x ^ (n + 1) / ((n + 1 : ℕ) : ℂ)) (-Complex.log (1 - x)) := by
    have := (hasSum_nat_add_iff' 1).2 h
    simpa using this
  refine (Equiv.pnatEquivNat.symm.hasSum_iff).1 ?_
  convert h1 using 2 with n
  simp [Function.comp, Equiv.pnatEquivNat_symm_apply]

theorem hasSum_pow_div_neg_log_multiset (S : Multiset ℂ) (hS : ∀ x ∈ S, ‖x‖ < 1) :
    HasSum (fun m : ℕ+ => (S.map fun x => x ^ (m : ℕ) / ((m : ℕ) : ℂ)).sum)
      (S.map fun x => -Complex.log (1 - x)).sum := by
  induction S using Multiset.induction_on with
  | empty => simpa using (hasSum_zero : HasSum (fun _ : ℕ+ => (0 : ℂ)) 0)
  | cons a S ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (hasSum_pnat_log (hS a (Multiset.mem_cons_self a S))).add
      (ih fun x hx => hS x (Multiset.mem_cons_of_mem hx))

theorem natpow_cpow (N : ℕ) (z : ℂ) (k : ℕ) : (((N ^ k : ℕ) : ℂ)) ^ z = ((N : ℂ) ^ z) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih, pow_succ]

theorem term_eq (A B : Multiset ℂ) (N : ℕ) (hN : 0 < N) (z : ℂ) (k : ℕ) (hk : 0 < k) :
    (A.map (· ^ k)).sum / (Real.sqrt ((k : ℝ) * (N : ℝ) ^ k) : ℂ) *
      (starRingEnd ℂ) ((B.map (· ^ k)).sum / (Real.sqrt ((k : ℝ) * (N : ℝ) ^ k) : ℂ)) *
      (((N ^ k : ℕ) : ℂ)) ^ (-z) =
    ((A.bind fun a => B.map fun b => a * (starRingEnd ℂ) b * (N : ℂ) ^ (-(1 + z))).map
      fun x => x ^ k / (k : ℂ)).sum := by
  rw [Multiset.map_bind, Multiset.sum_bind]
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have ht : ((Real.sqrt ((k : ℝ) * (N : ℝ) ^ k) : ℂ)) * (Real.sqrt ((k : ℝ) * (N : ℝ) ^ k) : ℂ) =
      (k : ℂ) * (N : ℂ) ^ k := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast; ring
  have hu : ((N : ℂ) ^ (-(1 + z))) ^ k = ((N : ℂ) ^ k)⁻¹ * ((N : ℂ) ^ (-z)) ^ k := by
    rw [neg_add, Complex.cpow_add _ _ hN', Complex.cpow_neg_one, mul_pow, inv_pow]
  have hc : (starRingEnd ℂ) (B.map (· ^ k)).sum = (B.map fun b => (starRingEnd ℂ) b ^ k).sum := by
    rw [map_multiset_sum, Multiset.map_map]; congr 1; apply Multiset.map_congr rfl; intro b _; simp
  have inner : ∀ a, ((B.map fun b => a * (starRingEnd ℂ) b * (N : ℂ) ^ (-(1 + z))).map
      fun x => x ^ k / (k : ℂ)).sum = a ^ k * (B.map fun b => (starRingEnd ℂ) b ^ k).sum *
        (((N : ℂ) ^ (-(1 + z))) ^ k / k) := by
    intro a
    rw [Multiset.map_map, mul_assoc, ← Multiset.sum_map_mul_right, ← Multiset.sum_map_mul_left]
    congr 1; apply Multiset.map_congr rfl; intro b _; simp only [Function.comp]; ring
  simp only [inner]
  rw [Multiset.sum_map_mul_right, Multiset.sum_map_mul_right, map_div₀, Complex.conj_ofReal, hc,
    natpow_cpow, hu]
  field_simp
  rw [sq, ht]
  field_simp

end ArtinGaloisProofs.i3
