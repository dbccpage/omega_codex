import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ExponentCalculus.ExtendedPoints

noncomputable section
set_option linter.unusedSectionVars false

namespace PadicSections
namespace G
namespace HR

open B FrattiniFrame

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

namespace BracketSumWeights

open SupportedGroupRingBracket BracketAtFixedPoints UnitMultisetProductFrobeniusPow PointwiseUnitMultisets PointExtensionValues ExtendedPointFrobenius

theorem unitGroupRingBracket_ne {k : Type} [Field k] (a : kˣ) : unitGroupRingBracket (a : k) = MonoidAlgebra.single a (1 : ℤ) := by
  unfold unitGroupRingBracket; rw [dif_pos a.ne_zero, Units.mk0_val]

theorem unitGroupRingBracket_zero {k : Type} [Field k] : unitGroupRingBracket (0 : k) = 0 := by
  unfold unitGroupRingBracket; rw [dif_neg (not_not.2 rfl)]

variable (X : ExponentCalculusContext p l n π)

theorem kpos (k : KKs (l := l) X.b X.q') : 1 ≤ (k : ℕ) := by
  have h := k.2
  simp only [KKs, Finset.mem_filter] at h
  rcases Nat.eq_zero_or_pos (k : ℕ) with h0 | h0
  · rw [h0, Nat.zero_mod] at h; exact absurd h.2 (by norm_num)
  · exact h0

theorem dvd_pow_mul_sub_one_and_one_le_div (hB : ExponentCalculusHypotheses X) {M : ℕ} (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 M) (ht : t ∈ FixedPointsWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 M)
    (hq : X.q' ∣ p ^ t.1.2.1 - 1) (j : ℕ) (hj : 1 ≤ j) :
    X.q' ∣ p ^ (t.1.2.1 * j) - 1 ∧ 1 ≤ (p ^ (t.1.2.1 * j) - 1) / X.q' := by
  have hd : 1 ≤ t.1.2.1 := (curveFamilyPointData_hyp2_of_HB X hB).1.1 t.1.1 t.1.2.1 ht.1.1
  have hp := (prime_of_HB X hB).two_le
  have hq' := one_lt_q_of_HB X hB
  have hdv : X.q' ∣ p ^ (t.1.2.1 * j) - 1 :=
    dvd_trans hq (by simpa [pow_mul] using Nat.sub_dvd_pow_sub_pow (p ^ t.1.2.1) 1 j)
  refine ⟨hdv, ?_⟩
  have h1 : 1 ≤ p ^ (t.1.2.1 * j) - 1 := by
    have : p ≤ p ^ (t.1.2.1 * j) := Nat.le_self_pow (Nat.mul_ne_zero (by omega) (by omega)) p
    omega
  exact Nat.succ_le_of_lt (Nat.div_pos (Nat.le_of_dvd (by omega) hdv) (by omega))

theorem chR_val {M : ℕ} (be : (s : {s // s ∈ X.PL}) → (Fin (M) → HPlace (kF (K := K) p) (X.C.L s.1)) → kF (K := K) p) (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 M)
    (hne : be (tsub X.C X.PL X.Gla X.m X.b t) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t) ≠ 0) :
    ((chR X be t : (IsLocalRing.ResidueField X.PP)ˣ) : (IsLocalRing.ResidueField X.PP)) =
      X.io t.1.1.s (be (tsub X.C X.PL X.Gla X.m X.b t) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b t) ^ ((p ^ t.1.2.1 - 1) / X.q')) := by
  unfold chR; rw [dif_pos ((map_ne_zero _).2 (pow_ne_zero _ hne))]; rfl

theorem um1 (hB : ExponentCalculusHypotheses X) (c : (IsLocalRing.ResidueField X.PP)ˣ) (M : Multiset (IsLocalRing.ResidueField X.PP)ˣ) :
    uMap X.PP (MonoidAlgebra.single (X.te c) 1 * ofUnitsMultiset (M.map fun e => X.te e)) =
      (M.map fun e => MonoidAlgebra.single (c * e) (1 : ℤ)).sum := by
  unfold ofUnitsMultiset
  rw [Multiset.map_map, ← Multiset.sum_map_mul_left, ← uHom_apply, map_multiset_sum, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro e _
  simp only [Function.comp_apply, MonoidAlgebra.single_mul_single, mul_one, uHom_apply, ← map_mul, uMap_single_teichmuller X hB]

variable {ι : Type}
  (H : ι → (s : {s // s ∈ X.PL}) → (Fin X.r₀ → HPlace (kF (K := K) p) (X.C.L s.1)) → X.C.L s.1)
  (rh : ι → KKs (l := l) X.b X.q' → ℕ)

def cl (is : List ι) {N : ℕ} (be : (s : {s // s ∈ X.PL}) → (Fin (X.r₀ + N) → HPlace (kF (K := K) p) (X.C.L s.1)) → kF (K := K) p) (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N)) : UnitsGroupRing₂ :=
  ∑ k : KKs (l := l) X.b X.q', brB X (fun s x => be s x ^ (k : ℕ)) t *
    ofUnitsMultiset ((ResidueUnitProductMultiset X H rh (pre X t) k is).map fun e => X.te e)

abbrev StepWeightIndex (is : List ι) : Type := Σ k : KKs (l := l) X.b X.q', Fin ((is.map fun i => rh i k).prod)

def ResidueUnitProductAt (is : List ι) {N : ℕ} (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N)) (ν : StepWeightIndex X rh is) : (IsLocalRing.ResidueField X.PP)ˣ :=
  (ResidueUnitProductMultiset X H rh (pre X t) ν.1 is).toList.getD ν.2 1

def ww (i : ι) (is : List ι) {N : ℕ} (be : (s : {s // s ∈ X.PL}) → (Fin (X.r₀ + N) → HPlace (kF (K := K) p) (X.C.L s.1)) → kF (K := K) p) (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N)) (ν : StepWeightIndex X rh is)
    (y : Fin 1 → CuspOrPoint (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n t.1.1) : (IsLocalRing.ResidueField X.PP) :=
  (ResidueUnitProductAt X H rh is t ν : (IsLocalRing.ResidueField X.PP)) * X.io t.1.1.s (stepPlaceValue X H i be (tsub X.C X.PL X.Gla X.m X.b (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t 1 y))
    (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t 1 y)) ^ ((ν.1 : ℕ) * ((p ^ t.1.2.1 - 1) / X.q')))

theorem stepWeights_value_at_extendedPoint (hB : ExponentCalculusHypotheses X) (hHi : ∀ i, H i ∈ LXf X.C X.PL X.ze X.m X.b X.r₀) (is : List ι) (i : ι) {N : ℕ}
    (be : (s : {s // s ∈ X.PL}) → (Fin (X.r₀ + N) → HPlace (kF (K := K) p) (X.C.L s.1)) → kF (K := K) p) (hbe : be ∈ DXf X.C X.PL X.ze X.m X.b (X.r₀ + N))
    (t : PointWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N)) (ht : t ∈ FixedPointsWithPlaces (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 0 (X.r₀ + N)) (hq : X.q' ∣ p ^ t.1.2.1 - 1)
    (j : ℕ) (hj : 1 ≤ j) (hP0 : ∀ i' k, ∃ α, P5 X H rh (pre X t) i' k α)
    (hPj : ∀ i' k, ∃ α, P5 X H rh ⟨⟨(pre X t).1.1, (pre X t).1.2.1 * j, (pre X t).1.2.2⟩, (pre X t).2⟩ i' k α)
    (y : Fin 1 → CuspOrPoint (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n t.1.1) :
    uMap X.PP (cl X H rh is (stepPlaceValue X H i be) (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t j y)) =
      ∑ ν : StepWeightIndex X rh is, unitGroupRingBracket (∏ i' ∈ Finset.range j, ww X H rh i is be t ν ((phA (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 1 t ^ i') y)) := by
  unfold cl
  rw [← uHom_apply, map_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [uHom_apply]
  have hexj := dvd_pow_mul_sub_one_and_one_le_div X hB t ht hq j hj
  have hk := kpos X k
  have hE : ResidueUnitProductMultiset X H rh (pre X (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t j y)) k is = (ResidueUnitProductMultiset X H rh (pre X t) k is).map (· ^ j) := by
    rw [pre_ext X t j y]
    exact pointExponent_pow X H rh (pre X t) ⟨⟨(pre X t).1.1, (pre X t).1.2.1 * j, (pre X t).1.2.2⟩, (pre X t).2⟩ rfl k j is
      (fun i' _ => pointMultiset_degree_mul_eq_pow X H rh (curveFamilyPointData_hyp2_of_HB X hB) (pre X t) (pre_mem X t ht) j hj i' k (hP0 i' k) (hPj i' k))
  have hprod : ∏ i' ∈ Finset.range j, stepPlaceValue X H i be (tsub X.C X.PL X.Gla X.m X.b (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t 1 ((phA (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 1 t ^ i') y)))
      (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t 1 ((phA (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 1 t ^ i') y))) ^ ((k : ℕ) * ((p ^ t.1.2.1 - 1) / X.q')) =
      stepPlaceValue X H i be (tsub X.C X.PL X.Gla X.m X.b (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t 1 y)) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t 1 y)) ^ ((k : ℕ) * ((p ^ (t.1.2.1 * j) - 1) / X.q')) := by
    rw [Finset.prod_congr rfl (fun i' _ => congrArg (· ^ ((k : ℕ) * ((p ^ t.1.2.1 - 1) / X.q')))
      (definableValue_frobenius_iterate X hB t ht y _ (extendedValue_mem X H hB hHi i be hbe) i'))]
    simp_rw [← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [← div_mul_geom_sum_eq_pow_sub_one_div (j := j) (prime_of_HB X hB).one_lt.le (by have := one_lt_q_of_HB X hB; omega) hq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    rw [pow_mul]; ring
  have hpr : ∀ a : Fin ((is.map fun i => rh i k).prod),
      ∏ i' ∈ Finset.range j, ww X H rh i is be t ⟨k, a⟩ ((phA (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 1 t ^ i') y) =
        (ResidueUnitProductAt X H rh is t ⟨k, a⟩ : (IsLocalRing.ResidueField X.PP)) ^ j *
          X.io t.1.1.s (stepPlaceValue X H i be (tsub X.C X.PL X.Gla X.m X.b (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t 1 y)) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t 1 y)) ^ ((k : ℕ) * ((p ^ (t.1.2.1 * j) - 1) / X.q'))) := by
    intro a
    simp only [ww]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← map_prod, hprod]
  by_cases hb0 : stepPlaceValue X H i be (tsub X.C X.PL X.Gla X.m X.b (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t 1 y)) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t 1 y)) = 0
  · have hl : brB X (fun s x => stepPlaceValue X H i be s x ^ (k : ℕ)) (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t j y) = 0 :=
      fixedPointBracket_zero X (stepPlaceValue X H i be) (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t j y) _ hk hexj.2 hb0
    rw [hl, zero_mul, uMap_zero]
    symm
    apply Finset.sum_eq_zero
    intro a _
    rw [hpr a, hb0, zero_pow (Nat.mul_ne_zero (by omega) (by omega)), map_zero, mul_zero, unitGroupRingBracket_zero]
  · have hc : ((chR X (stepPlaceValue X H i be) (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t j y) : (IsLocalRing.ResidueField X.PP)ˣ) : (IsLocalRing.ResidueField X.PP)) =
        X.io t.1.1.s (stepPlaceValue X H i be (tsub X.C X.PL X.Gla X.m X.b (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t 1 y)) (furtherPlacesOnCurve X.C X.PL X.Gla X.m X.b (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t 1 y)) ^ ((p ^ (t.1.2.1 * j) - 1) / X.q')) :=
      chR_val X (stepPlaceValue X H i be) (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t j y) hb0
    have hR : ∀ a : Fin ((is.map fun i => rh i k).prod),
        unitGroupRingBracket (∏ i' ∈ Finset.range j, ww X H rh i is be t ⟨k, a⟩ ((phA (CurveFamilyPointData X.C X.PL X.Gla X.m X.b) n 1 t ^ i') y)) =
          MonoidAlgebra.single ((ResidueUnitProductAt X H rh is t ⟨k, a⟩) ^ j * chR X (stepPlaceValue X H i be) (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t j y) ^ (k : ℕ)) 1 := by
      intro a
      rw [hpr a, ← unitGroupRingBracket_ne]
      congr 1
      rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hc, ← map_pow, ← pow_mul,
        mul_comm ((p ^ (t.1.2.1 * j) - 1) / X.q') (k : ℕ)]
    rw [fixedPointBracket_pow X (stepPlaceValue X H i be) (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t j y) (k : ℕ) hb0, um1 X hB, hE, Multiset.map_map,
      Finset.sum_congr rfl (fun a _ => hR a)]
    refine Eq.trans ?_ (sum_fin (fun e => MonoidAlgebra.single (e ^ j * chR X (stepPlaceValue X H i be) (extendPointByPlaces X.C X.PL X.Gla X.m X.b X.r₀ t j y) ^ (k : ℕ))
      (1 : ℤ)) 1 (ResidueUnitProductMultiset X H rh (pre X t) k is) _ (pointMultiset_EE_card X H rh (pre X t) k is)).symm
    congr 1
    apply Multiset.map_congr rfl
    intro e _
    simp only [Function.comp_apply]
    rw [mul_comm]

end BracketSumWeights
end HR
end G
end PadicSections
