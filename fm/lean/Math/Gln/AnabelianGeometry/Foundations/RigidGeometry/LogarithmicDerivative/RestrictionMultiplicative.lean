import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmicDerivative.Part05
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section
variable {K : Type} [CommRing K] (T : Subring K)

def PowerSeriesCoeffSubring : Subring (PowerSeries K) where
  carrier := {F | ∀ n, PowerSeries.coeff n F ∈ T}
  mul_mem' {F G} hF hG n := by
    rw [PowerSeries.coeff_mul]; exact T.sum_mem fun p _ => T.mul_mem (hF _) (hG _)
  one_mem' n := by rw [PowerSeries.coeff_one]; split_ifs; exacts [T.one_mem, T.zero_mem]
  add_mem' {F G} hF hG n := by rw [map_add]; exact T.add_mem (hF n) (hG n)
  zero_mem' n := by rw [map_zero]; exact T.zero_mem
  neg_mem' {F} hF n := by rw [map_neg]; exact T.neg_mem (hF n)

theorem C_mem_powerSeriesCoeffSubring (x : K) (hx : x ∈ T) : PowerSeries.C x ∈ PowerSeriesCoeffSubring T := fun n => by
  rw [PowerSeries.coeff_C]; split_ifs; exacts [hx, T.zero_mem]

theorem derivative_of_mem_ps (F : PowerSeries K) (hF : F ∈ PowerSeriesCoeffSubring T) : PowerSeries.derivative (R := K) F ∈ PowerSeriesCoeffSubring T := fun n => by
  rw [PowerSeries.coeff_derivative]; exact T.mul_mem (hF _) (T.add_mem (natCast_mem T n) T.one_mem)

theorem inverse_mem_powerSeriesCoeffSubring (F : PowerSeries K) (hF : F ∈ PowerSeriesCoeffSubring T) (u : K) (hu : u ∈ T)
    (h0 : PowerSeries.constantCoeff F * u = 1) : F * Ring.inverse F = 1 ∧ Ring.inverse F ∈ PowerSeriesCoeffSubring T := by
  let φ : PowerSeries T := PowerSeries.mk fun n => ⟨PowerSeries.coeff n F, hF n⟩
  let U : Tˣ := ⟨⟨PowerSeries.constantCoeff F, by simpa using hF 0⟩, ⟨u, hu⟩, Subtype.ext h0, Subtype.ext (by rw [mul_comm]; exact h0)⟩
  have hφ : PowerSeries.constantCoeff φ = (U : T) := by ext; simp [φ, U]
  have hinv := PowerSeries.mul_invOfUnit φ U hφ
  have hmap : PowerSeries.map T.subtype φ = F := by ext n; simp [φ]
  have hG := congrArg (PowerSeries.map T.subtype) hinv
  rw [map_mul, map_one, hmap] at hG
  have hunit : IsUnit F := IsUnit.of_mul_eq_one _ hG
  have heq : Ring.inverse F = PowerSeries.map T.subtype (PowerSeries.invOfUnit φ U) := by
    calc Ring.inverse F = Ring.inverse F * (F * PowerSeries.map T.subtype (PowerSeries.invOfUnit φ U)) := by rw [hG, mul_one]
      _ = _ := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hunit, one_mul]
  refine ⟨Ring.mul_inverse_cancel _ hunit, ?_⟩
  rw [heq]; intro n; simp
end

section
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O}
theorem h_eq_zero_of_mem_A₂ (C : PolarGapLaurentChart D S K) (x : K) (hx : x ∈ C.A) : C.h x = 0 := by
  have hax : C.a x = x := ((C.sp x).2.2.2.1).mp hx
  have hbx : C.b x = 0 := by rw [← hax]; exact (C.sp x).2.2.2.2.2.2.2.1
  rw [h_eq_sub_a_sub_b, hax, hbx]; ring
theorem coeff_eq_zero_of_mem_B_of_neg (C : PolarGapLaurentChart D S K) (x : K) (hx : x ∈ C.B) (j : Fin (r + 1)) (i : ℤ) (hi : i < 0) : C.co x j i = 0 := by
  have h0 := congrFun (((C.ft x).2.1).mp hx) (j, (-i - 1).toNat)
  simp only [po, Pi.zero_apply] at h0
  rwa [show (-(((-i - 1).toNat : ℤ) + 1)) = i by omega] at h0
end
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R}
  {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {S : Sv P r} {S' : Sv P r'}
theorem cover_eval_zero_eq_coeff_zero (S : Sv P r) (x : S.K) (j : Fin (r + 1)) : S.C.ev x j 0 = S.C.co x j 0 := by
  unfold Lr.ev
  rw [tsum_eq_single 0 (fun n hn => by rw [zero_pow hn, mul_zero])]
  simp
theorem restriction_add (S' : Sv P r') (x y : S.K) (j : Fin (r + 1)) :
    DiscPowerSeries₂ S' (x + y) j = DiscPowerSeries₂ S' x j + DiscPowerSeries₂ S' y j := by
  ext n; simp [DiscPowerSeries₂, map_add]
theorem restriction_sub (S' : Sv P r') (x y : S.K) (j : Fin (r + 1)) :
    DiscPowerSeries₂ S' (x - y) j = DiscPowerSeries₂ S' x j - DiscPowerSeries₂ S' y j := by
  ext n; simp [DiscPowerSeries₂, map_sub]
theorem discPowerSeries_const (S' : Sv P r') (s : ℂ_[l]) (j : Fin (r + 1)) :
    DiscPowerSeries₂ (S := S) S' (S.C.c s) j = PowerSeries.C (S'.C.c s) := by
  ext n; simp only [DiscPowerSeries₂, PowerSeries.coeff_mk, PowerSeries.coeff_C]
  rw [S.C.cs]
  by_cases h : n = 0
  · subst h; simp
  · simp [h]
theorem discPowerSeries_mul (S' : Sv P r') (x y : S.K) (hx : x ∈ S.C.B) (hy : y ∈ S.C.B) (j : Fin (r + 1)) :
    DiscPowerSeries₂ S' (x * y) j = DiscPowerSeries₂ S' x j * DiscPowerSeries₂ S' y j := by
  ext N
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [DiscPowerSeries₂, PowerSeries.coeff_mk, ← map_mul, ← map_sum]
  congr 1
  have hs := S.C.mu x y j N
  have hsum : HasSum (fun i => S.C.co x j i * S.C.co y j ((N : ℤ) - i))
      (∑ i ∈ (Finset.range (N + 1)).map Nat.castEmbedding, S.C.co x j i * S.C.co y j ((N : ℤ) - i)) :=
    hasSum_sum_of_ne_finset_zero (by
      intro i hi
      simp only [Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply, not_exists, not_and] at hi
      by_cases h0 : i < 0
      · rw [coeff_eq_zero_of_mem_B_of_neg S.C x hx j i h0, zero_mul]
      · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp h0)
        have : N < k := by by_contra hk; exact hi k (by omega) rfl
        rw [coeff_eq_zero_of_mem_B_of_neg S.C y hy j ((N : ℤ) - k) (by omega), mul_zero])
  rw [hs.unique hsum, Finset.sum_map]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N := by simp at hk; omega
  rw [Nat.castEmbedding_apply, show ((N : ℤ) - (k : ℤ)) = ((N - k : ℕ) : ℤ) by push_cast [Nat.cast_sub hk']; ring]
end
end PadicSections.G.LocalCurveModels
