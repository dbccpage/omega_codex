import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Unramified.NewtonStep

namespace AbsoluteGrothendieck.GaussFields.AlmostPurity₂

open Polynomial Classical

section

variable {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ)) (p : ℕ) (L : Subfield N)
  (d : WithTop ℝ)

def isApproxPthPower (z : N) : Prop := ∃ y ∈ L, 0 ≤ v y ∧ d ≤ v (z - y ^ p)

variable {v p L d}

theorem isApproxPthPower_add (hp : p.Prime) (hdp : d ≤ v (p : N)) {z w : N}
    (hz : isApproxPthPower v p L d z) (hw : isApproxPthPower v p L d w) : isApproxPthPower v p L d (z + w) := by
  obtain ⟨y, hyL, hy, hzy⟩ := hz
  obtain ⟨u, huL, hu, hwu⟩ := hw
  refine ⟨y + u, L.add_mem hyL huL, AddValuation.map_le_add v hy hu, ?_⟩
  set S := ∑ k ∈ Finset.Ioo 0 p, y ^ k * u ^ (p - k) * ((p.choose k / p : ℕ) : N) with hS
  have hSO : S ∈ addValuationIntegers v := Subring.sum_mem _ fun k _ => Subring.mul_mem _
    (Subring.mul_mem _ (Subring.pow_mem _ hy _) (Subring.pow_mem _ hu _)) (natCast_mem_addValuationIntegers v _)
  have e : z + w - (y + u) ^ p = (z - y ^ p) + (w - u ^ p) + -((p : N) * S) := by
    rw [add_pow_prime_eq' hp y u]; ring
  rw [e]
  refine AddValuation.map_le_add v (AddValuation.map_le_add v hzy hwu) ?_
  rw [AddValuation.map_neg, AddValuation.map_mul]
  exact le_trans hdp (le_add_of_nonneg_right hSO)

theorem isApproxPthPower_mul {z w : N} (hzO : 0 ≤ v z)
    (hz : isApproxPthPower v p L d z) (hw : isApproxPthPower v p L d w) : isApproxPthPower v p L d (z * w) := by
  obtain ⟨y, hyL, hy, hzy⟩ := hz
  obtain ⟨u, huL, hu, hwu⟩ := hw
  refine ⟨y * u, L.mul_mem hyL huL, by rw [AddValuation.map_mul]; exact add_nonneg hy hu, ?_⟩
  have e : z * w - (y * u) ^ p = z * (w - u ^ p) + u ^ p * (z - y ^ p) := by ring
  rw [e]
  have hup : 0 ≤ v (u ^ p) := Subring.pow_mem (addValuationIntegers v) hu p
  refine AddValuation.map_le_add v ?_ ?_
  · rw [AddValuation.map_mul]; exact le_trans hwu (le_add_of_nonneg_left hzO)
  · rw [AddValuation.map_mul]; exact le_trans hzy (le_add_of_nonneg_left hup)

theorem isApproxPthPower_pow {y : N} (hyL : y ∈ L) (hy : 0 ≤ v y) : isApproxPthPower v p L d (y ^ p) :=
  ⟨y, hyL, hy, by simp [AddValuation.map_zero]⟩

theorem isApproxPthPower_congr {z w : N} (hz : isApproxPthPower v p L d z) (h : d ≤ v (w - z)) :
    isApproxPthPower v p L d w := by
  obtain ⟨y, hyL, hy, hzy⟩ := hz
  refine ⟨y, hyL, hy, ?_⟩
  have e : w - y ^ p = (w - z) + (z - y ^ p) := by ring
  rw [e]; exact AddValuation.map_le_add v h hzy

def approxPthPowerSubring (hp : p.Prime) (hdp : d ≤ v (p : N)) (hneg : isApproxPthPower v p L d (-1)) : Subring N where
  carrier := {z | z ∈ L ∧ 0 ≤ v z ∧ isApproxPthPower v p L d z}
  mul_mem' {a b} ha hb := ⟨L.mul_mem ha.1 hb.1, Subring.mul_mem (addValuationIntegers v) ha.2.1 hb.2.1,
    isApproxPthPower_mul ha.2.1 ha.2.2 hb.2.2⟩
  one_mem' := ⟨L.one_mem, by simp [AddValuation.map_one],
    by simpa using isApproxPthPower_pow (p := p) (d := d) L.one_mem (by simp [AddValuation.map_one] : 0 ≤ v (1 : N))⟩
  add_mem' {a b} ha hb := ⟨L.add_mem ha.1 hb.1, Subring.add_mem (addValuationIntegers v) ha.2.1 hb.2.1,
    isApproxPthPower_add hp hdp ha.2.2 hb.2.2⟩
  zero_mem' := ⟨L.zero_mem, by simp [AddValuation.map_zero],
    ⟨0, L.zero_mem, by simp [AddValuation.map_zero], by
      rw [zero_pow hp.ne_zero, sub_zero, AddValuation.map_zero]; exact le_top⟩⟩
  neg_mem' {a} ha := by
    refine ⟨L.neg_mem ha.1, Subring.neg_mem (addValuationIntegers v) ha.2.1, ?_⟩
    have h1 : (0 : WithTop ℝ) ≤ v (-1 : N) := by rw [AddValuation.map_neg, AddValuation.map_one]
    simpa using isApproxPthPower_mul h1 hneg ha.2.2

theorem mem_approxPthPowerSubring {hp : p.Prime} {hdp : d ≤ v (p : N)} {hneg : isApproxPthPower v p L d (-1)} {z : N} :
    z ∈ approxPthPowerSubring hp hdp hneg ↔ z ∈ L ∧ 0 ≤ v z ∧ isApproxPthPower v p L d z := Iff.rfl

theorem inv_mem_approxPthPowerSubring {hp : p.Prime} {hdp : d ≤ v (p : N)} {hneg : isApproxPthPower v p L d (-1)} {u : N}
    (hu : u ∈ approxPthPowerSubring hp hdp hneg) (hu0 : v u = 0) : u⁻¹ ∈ approxPthPowerSubring hp hdp hneg := by
  have hne : u ≠ 0 := by
    intro h; rw [h, AddValuation.map_zero] at hu0; exact WithTop.top_ne_zero hu0
  have hvi : v u⁻¹ = 0 := by rw [AddValuation.map_inv, hu0, neg_zero]
  have e : u⁻¹ = u ^ (p - 1) * (u⁻¹) ^ p := by
    have h2 : (u⁻¹) ^ p = (u⁻¹) ^ (p - 1) * u⁻¹ := by
      rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
    rw [h2, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hne, one_pow, one_mul]
  rw [e]
  refine Subring.mul_mem _ (Subring.pow_mem _ hu _) ?_
  exact ⟨L.pow_mem (L.inv_mem hu.1) _, Subring.pow_mem (addValuationIntegers v) (le_of_eq hvi.symm) _,
    isApproxPthPower_pow (L.inv_mem hu.1) (le_of_eq hvi.symm)⟩

theorem eval_mem_approxPthPowerSubring {hp : p.Prime} {hdp : d ≤ v (p : N)} {hneg : isApproxPthPower v p L d (-1)}
    {f : N[X]} (hf : ∀ i, f.coeff i ∈ approxPthPowerSubring hp hdp hneg) {z : N}
    (hz : z ∈ approxPthPowerSubring hp hdp hneg) : f.eval z ∈ approxPthPowerSubring hp hdp hneg := by
  rw [eval_eq_sum_range]
  exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hf i) (Subring.pow_mem _ hz _)

end

theorem exists_pos_real_le_of_pos_withTop (a : WithTop ℝ) (h : 0 < a) : ∃ t : ℝ, 0 < t ∧ (t : WithTop ℝ) ≤ a := by
  induction a using WithTop.recTopCoe with
  | top => exact ⟨1, one_pos, le_top⟩
  | coe r => exact ⟨r, by exact_mod_cast h, le_rfl⟩

end AbsoluteGrothendieck.GaussFields.AlmostPurity₂
