import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ResidueData

namespace PadicSections.G.HR

open Polynomial

variable {F : Type} [Field F]

theorem gaussSetIsValuationRingAll_coeff_mul_le {p q : F[X]} {m n : ℕ} (hp : p.natDegree ≤ m)
    (hq : q.natDegree ≤ n) : (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    dsimp only at hij
    by_cases hi : m < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hi), zero_mul]
    · have hj : n < j := by
        by_contra hj
        apply hne
        exact Prod.ext (show i = m by omega) (show j = n by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hj), mul_zero]
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (rfl : (m, n).1 + (m, n).2 = m + n)) h

theorem gaussSetIsValuationRingAll_algMap_ne {q : F[X]} (hq : q ≠ 0) : algebraMap F[X] (RatFunc F) q ≠ 0 :=
  (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).2 hq

def ratFuncDegreeLeSet (F : Type) [Field F] : Set (RatFunc F) :=
  {r | ∃ p q : F[X], q ≠ 0 ∧ p.natDegree ≤ q.natDegree ∧
    r = algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q}

theorem gaussSetIsValuationRingAll_inf_wd {p q p' q' : F[X]} (hq : q ≠ 0) (hq' : q' ≠ 0)
    (hp : p.natDegree ≤ q.natDegree) (hp' : p'.natDegree ≤ q'.natDegree)
    (h : algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q =
      algebraMap F[X] (RatFunc F) p' / algebraMap F[X] (RatFunc F) q') :
    p.coeff q.natDegree / q.leadingCoeff = p'.coeff q'.natDegree / q'.leadingCoeff := by
  rw [div_eq_div_iff (gaussSetIsValuationRingAll_algMap_ne hq) (gaussSetIsValuationRingAll_algMap_ne hq'), ← map_mul, ← map_mul] at h
  have h2 := RatFunc.algebraMap_injective F h
  have h3 := congrArg (fun r => r.coeff (q.natDegree + q'.natDegree)) h2
  rw [gaussSetIsValuationRingAll_coeff_mul_le hp le_rfl, add_comm, gaussSetIsValuationRingAll_coeff_mul_le hp' le_rfl,
    Polynomial.coeff_natDegree, Polynomial.coeff_natDegree] at h3
  rw [div_eq_div_iff (leadingCoeff_ne_zero.2 hq) (leadingCoeff_ne_zero.2 hq')]
  exact h3

theorem gaussSetIsValuationRingAll_inf_addDeg {p q p' q' : F[X]} (hq : q ≠ 0) (hq' : q' ≠ 0)
    (hp : p.natDegree ≤ q.natDegree) (hp' : p'.natDegree ≤ q'.natDegree) :
    (p * q' + q * p').natDegree ≤ (q * q').natDegree := by
  rw [natDegree_mul hq hq']
  exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by omega))
    (natDegree_mul_le.trans (by omega)))

theorem gaussSetIsValuationRingAll_inf_mulDeg {p q p' q' : F[X]} (hq : q ≠ 0) (hq' : q' ≠ 0)
    (hp : p.natDegree ≤ q.natDegree) (hp' : p'.natDegree ≤ q'.natDegree) :
    (p * p').natDegree ≤ (q * q').natDegree := by
  rw [natDegree_mul hq hq']
  exact natDegree_mul_le.trans (by omega)

def ratFuncSubringAtInfty (F : Type) [Field F] : Subring (RatFunc F) where
  carrier := ratFuncDegreeLeSet F
  mul_mem' := by
    rintro _ _ ⟨p, q, hq, hp, rfl⟩ ⟨p', q', hq', hp', rfl⟩
    exact ⟨p * p', q * q', mul_ne_zero hq hq', gaussSetIsValuationRingAll_inf_mulDeg hq hq' hp hp', by
      rw [map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, one_ne_zero, le_rfl, by simp⟩
  add_mem' := by
    rintro _ _ ⟨p, q, hq, hp, rfl⟩ ⟨p', q', hq', hp', rfl⟩
    exact ⟨p * q' + q * p', q * q', mul_ne_zero hq hq', gaussSetIsValuationRingAll_inf_addDeg hq hq' hp hp', by
      rw [map_add, map_mul, map_mul, map_mul,
        div_add_div _ _ (gaussSetIsValuationRingAll_algMap_ne hq) (gaussSetIsValuationRingAll_algMap_ne hq')]⟩
  zero_mem' := ⟨0, 1, one_ne_zero, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨p, q, hq, hp, rfl⟩
    exact ⟨-p, q, hq, by rwa [natDegree_neg], by rw [map_neg, neg_div]⟩

open Classical in
noncomputable def ratFuncValueAtInfty (r : RatFunc F) : F :=
  if hh : r ∈ ratFuncDegreeLeSet F then
    hh.choose.coeff hh.choose_spec.choose.natDegree / hh.choose_spec.choose.leadingCoeff
  else 0

theorem ratFuncValueAtInfty_eq {p q : F[X]} (hq : q ≠ 0) (hp : p.natDegree ≤ q.natDegree) :
    ratFuncValueAtInfty (algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q) =
      p.coeff q.natDegree / q.leadingCoeff := by
  have hm : algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q ∈ ratFuncDegreeLeSet F :=
    ⟨p, q, hq, hp, rfl⟩
  unfold ratFuncValueAtInfty
  rw [dif_pos hm]
  obtain ⟨hq0, hp0, h0⟩ := hm.choose_spec.choose_spec
  exact gaussSetIsValuationRingAll_inf_wd hq0 hq hp0 hp h0.symm

noncomputable def ratFuncResidueDataAtInfty (F : Type) [Field F] : residueMapData (RatFunc F) F where
  S := ratFuncSubringAtInfty F
  Φ := ratFuncValueAtInfty
  map_one := by
    have e : (1 : RatFunc F) = algebraMap F[X] (RatFunc F) 1 / algebraMap F[X] (RatFunc F) 1 := by
      simp
    rw [e, ratFuncValueAtInfty_eq one_ne_zero le_rfl]
    simp
  map_add := by
    rintro _ ⟨p, q, hq, hp, rfl⟩ _ ⟨p', q', hq', hp', rfl⟩
    have key : algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q +
        algebraMap F[X] (RatFunc F) p' / algebraMap F[X] (RatFunc F) q' =
        algebraMap F[X] (RatFunc F) (p * q' + q * p') / algebraMap F[X] (RatFunc F) (q * q') := by
      rw [map_add, map_mul, map_mul, map_mul,
        div_add_div _ _ (gaussSetIsValuationRingAll_algMap_ne hq) (gaussSetIsValuationRingAll_algMap_ne hq')]
    rw [key, ratFuncValueAtInfty_eq (mul_ne_zero hq hq') (gaussSetIsValuationRingAll_inf_addDeg hq hq' hp hp'),
      ratFuncValueAtInfty_eq hq hp, ratFuncValueAtInfty_eq hq' hp', natDegree_mul hq hq', coeff_add,
      gaussSetIsValuationRingAll_coeff_mul_le hp le_rfl, gaussSetIsValuationRingAll_coeff_mul_le le_rfl hp', leadingCoeff_mul,
      Polynomial.coeff_natDegree, Polynomial.coeff_natDegree,
      div_add_div _ _ (leadingCoeff_ne_zero.2 hq) (leadingCoeff_ne_zero.2 hq')]
  map_mul := by
    rintro _ ⟨p, q, hq, hp, rfl⟩ _ ⟨p', q', hq', hp', rfl⟩
    have key : algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q *
        (algebraMap F[X] (RatFunc F) p' / algebraMap F[X] (RatFunc F) q') =
        algebraMap F[X] (RatFunc F) (p * p') / algebraMap F[X] (RatFunc F) (q * q') := by
      rw [map_mul, map_mul, div_mul_div_comm]
    rw [key, ratFuncValueAtInfty_eq (mul_ne_zero hq hq') (gaussSetIsValuationRingAll_inf_mulDeg hq hq' hp hp'),
      ratFuncValueAtInfty_eq hq hp, ratFuncValueAtInfty_eq hq' hp', natDegree_mul hq hq',
      gaussSetIsValuationRingAll_coeff_mul_le hp hp', leadingCoeff_mul, div_mul_div_comm]
  inv_mem := by
    rintro _ ⟨p, q, hq, hp, rfl⟩ h
    rw [ratFuncValueAtInfty_eq hq hp] at h
    have hc : p.coeff q.natDegree ≠ 0 := by intro h0; apply h; rw [h0, zero_div]
    have hp0 : p ≠ 0 := by rintro rfl; exact hc (coeff_zero _)
    exact ⟨q, p, hp0, le_natDegree_of_ne_zero hc, by rw [inv_div]⟩
  val x := by
    by_cases hx : x = 0
    · left; rw [hx]; exact (ratFuncSubringAtInfty F).zero_mem
    · by_cases h : x.num.natDegree ≤ x.denom.natDegree
      · exact Or.inl ⟨x.num, x.denom, x.denom_ne_zero, h, (RatFunc.num_div_denom x).symm⟩
      · refine Or.inr ⟨x.denom, x.num, RatFunc.num_ne_zero hx, le_of_lt (not_le.1 h), ?_⟩
        calc x⁻¹ = (algebraMap F[X] (RatFunc F) x.num / algebraMap F[X] (RatFunc F) x.denom)⁻¹ := by
              rw [RatFunc.num_div_denom]
          _ = _ := inv_div _ _
  surj y := by
    refine ⟨algebraMap F[X] (RatFunc F) (C y) / algebraMap F[X] (RatFunc F) 1,
      ⟨C y, 1, one_ne_zero, by simp, rfl⟩, ?_⟩
    rw [ratFuncValueAtInfty_eq one_ne_zero (by simp)]
    simp

theorem ratFuncResidueDataAtInfty_S (x : RatFunc F) : x ∈ (ratFuncResidueDataAtInfty F).S ↔ x ∈ ratFuncDegreeLeSet F :=
  Iff.rfl

theorem ratFuncResidueDataAtInfty_Φ (x : RatFunc F) : (ratFuncResidueDataAtInfty F).Φ x = ratFuncValueAtInfty x := rfl

theorem ratFuncDegreeLeSet_eq : ratFuncDegreeLeSet F = projLineLocalRing (none : Option F) := by
  ext r
  simp only [projLineLocalRing, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, q, hq, hd, rfl⟩
    by_cases hp : p = 0
    · left; simp [hp]
    · right
      rw [RatFunc.intDegree_div (gaussSetIsValuationRingAll_algMap_ne hp) (gaussSetIsValuationRingAll_algMap_ne hq),
        RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
      omega
  · rintro (rfl | h)
    · exact ⟨0, 1, one_ne_zero, by simp, by simp⟩
    · refine ⟨r.num, r.denom, r.denom_ne_zero, ?_, (RatFunc.num_div_denom r).symm⟩
      unfold RatFunc.intDegree at h
      omega

theorem ratFuncValueAtInfty_const (r : F) : ratFuncValueAtInfty (algebraMap F (RatFunc F) r) = r := by
  have e : algebraMap F (RatFunc F) r =
      algebraMap F[X] (RatFunc F) (C r) / algebraMap F[X] (RatFunc F) 1 := by
    rw [map_one, div_one, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  rw [e, ratFuncValueAtInfty_eq one_ne_zero (by simp)]
  simp

theorem exists_div_eq_inv_X_zpow_mul {p q : F[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ i : ℤ, ∃ w ∈ ratFuncDegreeLeSet F, ratFuncValueAtInfty w ≠ 0 ∧
      algebraMap F[X] (RatFunc F) p / algebraMap F[X] (RatFunc F) q =
        (RatFunc.X : RatFunc F)⁻¹ ^ i * w := by
  have hX : (RatFunc.X : RatFunc F) ≠ 0 := RatFunc.X_ne_zero
  have hAq := gaussSetIsValuationRingAll_algMap_ne hq
  by_cases h : q.natDegree ≤ p.natDegree
  · obtain ⟨n, hn⟩ : ∃ n, p.natDegree = q.natDegree + n := ⟨p.natDegree - q.natDegree, by omega⟩
    have hq2 : q * X ^ n ≠ 0 := mul_ne_zero hq (pow_ne_zero _ X_ne_zero)
    have hd : (q * X ^ n).natDegree = p.natDegree := by rw [natDegree_mul_X_pow n hq]; omega
    refine ⟨-(n : ℤ), _, ⟨p, q * X ^ n, hq2, hd.ge, rfl⟩, ?_, ?_⟩
    · rw [ratFuncValueAtInfty_eq hq2 hd.ge, hd, coeff_natDegree, leadingCoeff_mul_X_pow]
      exact div_ne_zero (leadingCoeff_ne_zero.2 hp) (leadingCoeff_ne_zero.2 hq)
    · rw [zpow_neg, zpow_natCast, inv_pow, inv_inv, map_mul, map_pow, RatFunc.algebraMap_X]
      field_simp
  · obtain ⟨n, hn⟩ : ∃ n, q.natDegree = p.natDegree + n := ⟨q.natDegree - p.natDegree, by omega⟩
    have hp2 : p * X ^ n ≠ 0 := mul_ne_zero hp (pow_ne_zero _ X_ne_zero)
    have hd : (p * X ^ n).natDegree = q.natDegree := by rw [natDegree_mul_X_pow n hp]; omega
    refine ⟨(n : ℤ), _, ⟨p * X ^ n, q, hq, hd.le, rfl⟩, ?_, ?_⟩
    · rw [ratFuncValueAtInfty_eq hq hd.le, hn, coeff_mul_X_pow, coeff_natDegree]
      exact div_ne_zero (leadingCoeff_ne_zero.2 hp) (leadingCoeff_ne_zero.2 hq)
    · rw [zpow_natCast, inv_pow, map_mul, map_pow, RatFunc.algebraMap_X]
      field_simp

theorem gaussSetIsValuationRingAll_inf_decomp (w : RatFunc F) (hw : w ≠ 0) :
    ∃ i : ℤ, ∃ w' ∈ (ratFuncResidueDataAtInfty F).S, (ratFuncResidueDataAtInfty F).Φ w' ≠ 0 ∧
      w = (RatFunc.X : RatFunc F)⁻¹ ^ i * w' := by
  obtain ⟨i, w', hw', h1, h2⟩ := exists_div_eq_inv_X_zpow_mul (RatFunc.num_ne_zero hw) w.denom_ne_zero
  exact ⟨i, w', hw', h1, by rw [← h2, RatFunc.num_div_denom]⟩

end PadicSections.G.HR
