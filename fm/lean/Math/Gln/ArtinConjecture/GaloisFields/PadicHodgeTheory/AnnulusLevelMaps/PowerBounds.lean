import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.AnnulusLevelMaps.TensorMap
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
open PadicHodge ArtinGalois.AinfAnnulus ArtinGalois.BdRPlusMapByLevels
open scoped TensorProduct
namespace ArtinGaloisProofs.lvl178
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section Bds
variable (E : IntermediateField ℚ_[p] (Qp p)) [FiniteDimensional ℚ_[p] E] (k : ℕ)

theorem BB_eq_zero_of_level_zero (hk : k = 0) (b : BB E k) : b = 0 := by
  subst hk
  have h1 : (1 : IntegralLevelTensorRing E 0) = 0 := by simpa using ξC_pow E 0
  have h2 : (1 : BB E 0) = 0 := by rw [← map_one (ιB E 0), h1, map_zero]
  rw [← mul_one b, h2, mul_zero]

theorem Bd_triv (hk : k = 0) (c : ℕ) (b : BB E k) : Bd p (ιB E k) c b :=
  ⟨0, (BB_eq_zero_of_level_zero E k hk _).trans (BB_eq_zero_of_level_zero E k hk _).symm⟩

theorem bd_one_tB : Bd p (ιB E k) 1 (tB E k) :=
  ⟨ξC E k, by rw [tB, pow_one, ← mul_assoc, mul_comm (p : BB E k), mul_assoc, natCast_mul_pinv, mul_one]⟩

theorem bd_one_pinv : Bd p (ιB E k) 1 (primeInverse E k) := ⟨1, by rw [map_one, pow_one, natCast_mul_pinv]⟩

theorem bd_SB : Bd p (ιB E k) (k - 1) (GeometricSumXiDivP E k) := by
  refine Bd_sum (ιB E k) _ _ fun j hj => ?_
  have := Bd_pow (ιB E k) (bd_one_tB E k) j
  rw [one_mul] at this
  exact Bd_mono (ιB E k) (by have := Finset.mem_range.1 hj; omega) this

theorem isPowBounded_geometricSumXiDivP_pow (hk : 1 ≤ k) (q : ℕ) : Bd p (ιB E k) ((k - 1) * k) (GeometricSumXiDivP E k ^ q) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have e : GeometricSumXiDivP E (k' + 1) = 1 + tB E (k' + 1) * ∑ i ∈ Finset.range k', tB E (k' + 1) ^ i := by
    rw [GeometricSumXiDivP, Finset.sum_range_succ', pow_zero, Finset.mul_sum]
    simp only [pow_succ']
    exact add_comm _ _
  rw [e]
  refine Bd_one_add_pow (ιB E _) ?_ ?_ q
  · have := Bd_add (ιB E _) (bd_SB E (k' + 1)) (Bd_neg (ιB E _) (Bd_mono (ιB E _) (Nat.zero_le (k' + 1 - 1))
      (⟨1, by simp⟩ : Bd p (ιB E (k' + 1)) 0 1)))
    rw [e] at this
    have h' : ∀ X : BB E (k' + 1), 1 + X + -1 = X := fun X => by abel
    rwa [h'] at this
  · rw [mul_pow, tB_pow_eq_zero, zero_mul]

variable {O : Type} [CommRing O] [Algebra (Polynomial ℤ_[p]) O] (ιO : O →+* Qp p) (hE : ∀ o, ιO o ∈ E)
  (hb : ∀ o, ‖ιO o‖ ≤ 1) (n : ℕ)

theorem bd_zero_hA (a : Ainf p) : Bd p (ιB E k) 0 (hA E k n a) := Bd_of (ιB E k) 0 _

theorem bd_Yb : Bd p (ιB E k) k (TwistedCoordinateY E k ιO hE hb n) := by
  have := Bd_mul (ιB E k) (Bd_mul (ιB E k) (Bd_of (ιB E k) 0 (toIntegralLevelTensorRing E k ιO hE hb (PolynomialVariableImage p O)))
    (by simpa using Bd_pow (ιB E k) (bd_zero_hA E k n (u p)) (p ^ n - 1)))
    (Bd_mul (ιB E k) (bd_SB E k) (bd_one_pinv E k))
  rcases Nat.eq_zero_or_pos k with hk | hk
  · exact Bd_triv E k hk _ _
  · exact Bd_mono (ιB E k) (by omega) this

theorem Yb_pow_p_pow (c0 : IntegralLevelTensorRing E k) (hc : coordinateInLevelRing E k ιO hE hb ^ p ^ n = (p : BB E k) * ιB E k c0) :
    TwistedCoordinateY E k ιO hE hb n ^ p ^ n = ιB E k c0 * GeometricSumXiDivP E k := by
  calc TwistedCoordinateY E k ιO hE hb n ^ p ^ n
      = (ιB E k (uC E k) * (GeometricSumXiDivP E k * primeInverse E k)) * TwistedCoordinateY E k ιO hE hb n ^ p ^ n := by rw [uC_mul_SB_mul_pinv, one_mul]
    _ = (ιB E k (uC E k) * TwistedCoordinateY E k ιO hE hb n ^ p ^ n) * (GeometricSumXiDivP E k * primeInverse E k) := by ac_rfl
    _ = ((p : BB E k) * ιB E k c0) * (GeometricSumXiDivP E k * primeInverse E k) := by
        rw [← uB_pow_p_pow, ← mul_pow, uB_mul_Yb, hc]
    _ = ιB E k c0 * GeometricSumXiDivP E k * ((p : BB E k) * primeInverse E k) := by ac_rfl
    _ = ιB E k c0 * GeometricSumXiDivP E k := by rw [natCast_mul_pinv, mul_one]

theorem bd_Yb_pow (c0 : IntegralLevelTensorRing E k) (hc : coordinateInLevelRing E k ιO hE hb ^ p ^ n = (p : BB E k) * ιB E k c0) (i : ℕ) :
    Bd p (ιB E k) ((k - 1) * k + k * p ^ n) (TwistedCoordinateY E k ιO hE hb n ^ i) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · exact Bd_triv E k hk _ _
  rw [← Nat.div_add_mod i (p ^ n), pow_add, pow_mul, Yb_pow_p_pow E k ιO hE hb n c0 hc, mul_pow, ← map_pow]
  refine Bd_mul (ιB E k) (bounded_map_mul (ιB E k) _ (isPowBounded_geometricSumXiDivP_pow E k hk _)) ?_
  have := Bd_pow (ιB E k) (bd_Yb E k ιO hE hb n) (i % p ^ n)
  exact Bd_mono (ιB E k) (Nat.mul_le_mul_left k (Nat.mod_lt _ (pow_pos (Fact.out : p.Prime).pos n)).le) this

variable (z0 w0 w1 : IntegralLevelTensorRing E k) (m : ℕ)

theorem bd_one_Zb : Bd p (ιB E k) 1 (TwistedCoordinateZ E k n (ιB E k z0 * primeInverse E k)) := by
  have := Bd_mul (ιB E k) (by simpa using Bd_pow (ιB E k) (bd_zero_hA E k n (u p)) p)
    (bounded_map_mul (ιB E k) z0 (bd_one_pinv E k))
  rw [TwistedCoordinateZ, uB]; simpa using this

theorem Zb_pow_eq (hn : 1 ≤ n) (hm : m = (p - 1) * p ^ (n - 1))
    (hx : coordinateInLevelRing E k ιO hE hb * (ιB E k z0 * primeInverse E k) = 1)
    (hv : coordinateInLevelRing E k ιO hE hb ^ m = (p : BB E k) * ιB E k w0) (hw : w0 * w1 = 1) :
    TwistedCoordinateZ E k n (ιB E k z0 * primeInverse E k) ^ m =
      ιB E k ((p : IntegralLevelTensorRing E k) ^ (p - 2) * w1) * (1 - tB E k) ^ (p - 1) := by
  set xi := ιB E k z0 * primeInverse E k
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have e1 : xi ^ m = primeInverse E k * ιB E k w1 := by
    calc xi ^ m = xi ^ m * ((p : BB E k) * primeInverse E k) * (ιB E k w0 * ιB E k w1) := by
          rw [natCast_mul_pinv, ← map_mul, hw, map_one, mul_one, mul_one]
      _ = ((p : BB E k) * ιB E k w0 * xi ^ m) * (primeInverse E k * ιB E k w1) := by ac_rfl
      _ = primeInverse E k * ιB E k w1 := by rw [← hv, ← mul_pow, hx, one_pow, one_mul]
  have hexp : p * m = p ^ n * (p - 1) := by
    have e : p ^ n = p ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [hm, e]; ring
  have huC : ιB E k (uC E k) = (p : BB E k) * (1 - tB E k) := by
    rw [uC_eq_prime_sub_xi, map_sub, map_natCast, mul_sub, mul_one, tB, ← mul_assoc, mul_comm (p : BB E k), mul_assoc, natCast_mul_pinv,
      mul_one]
  have hp1 : ((p : BB E k) * (1 - tB E k)) ^ (p - 1) = (p : BB E k) ^ (p - 2) * (p : BB E k) * (1 - tB E k) ^ (p - 1) := by
    rw [mul_pow, ← pow_succ, show p - 2 + 1 = p - 1 by omega]
  calc TwistedCoordinateZ E k n xi ^ m = uB E k n ^ (p * m) * xi ^ m := by rw [TwistedCoordinateZ, mul_pow, pow_mul]
    _ = (uB E k n ^ p ^ n) ^ (p - 1) * (primeInverse E k * ιB E k w1) := by rw [e1, hexp, pow_mul]
    _ = ((p : BB E k) * (1 - tB E k)) ^ (p - 1) * (primeInverse E k * ιB E k w1) := by rw [uB_pow_p_pow, huC]
    _ = ((p : BB E k) ^ (p - 2) * ιB E k w1) * (1 - tB E k) ^ (p - 1) * ((p : BB E k) * primeInverse E k) := by
        rw [hp1]; ac_rfl
    _ = _ := by rw [natCast_mul_pinv, mul_one, map_mul, map_pow, map_natCast]

theorem bd_Zb_pow (hn : 1 ≤ n) (hm : m = (p - 1) * p ^ (n - 1))
    (hx : coordinateInLevelRing E k ιO hE hb * (ιB E k z0 * primeInverse E k) = 1)
    (hv : coordinateInLevelRing E k ιO hE hb ^ m = (p : BB E k) * ιB E k w0) (hw : w0 * w1 = 1) (j : ℕ) :
    Bd p (ιB E k) (k + m) (TwistedCoordinateZ E k n (ιB E k z0 * primeInverse E k) ^ j) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · exact Bd_triv E k hk _ _
  have hm0 : 0 < m := by
    rw [hm]; exact Nat.mul_pos (by have := (Fact.out : p.Prime).two_le; omega) (pow_pos (Fact.out : p.Prime).pos _)
  rw [← Nat.div_add_mod j m, pow_add, pow_mul, Zb_pow_eq E k ιO hE hb n z0 w0 w1 m hn hm hx hv hw, mul_pow, ← map_pow,
    ← pow_mul, sub_eq_add_neg]
  refine Bd_mul (ιB E k) (bounded_map_mul (ιB E k) _ ?_) ?_
  · have := Bd_one_add_pow (ιB E k) (Bd_neg (ιB E k) (bd_one_tB E k)) (by rw [neg_pow, tB_pow_eq_zero, mul_zero])
      ((p - 1) * (j / m))
    rwa [one_mul] at this
  · have := Bd_pow (ιB E k) (bd_one_Zb E k n z0) (j % m)
    rw [one_mul] at this
    exact Bd_mono (ιB E k) (Nat.mod_lt _ hm0).le this

end Bds
end
end ArtinGaloisProofs.lvl178
