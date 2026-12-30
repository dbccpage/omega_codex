import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CharacterFamily.ExponentialSeries
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CharacterFamily.Characters
import Gln.Reciprocity.RegularWeight.Families.WeightChange.DiscDensity

set_option autoImplicit false
set_option maxSynthPendingDepth 3
open IsLocalRing PeriodModule PeriodModule.ExpSeriesCoefficients PeriodModule.ExpSeriesCongruence
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineUnitCharacters
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (h : CompleteLocalExpLog p) (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E)

def cc (o : LocalLiftingRing.OE E) : LocalLiftingRing.OE E := IntegralExponentialPower.qd h E 0 (o ^ p)

omit [FiniteDimensional ℚ_[p] E] in
theorem p2_dvd {o : LocalLiftingRing.OE E} (ho : (p : LocalLiftingRing.OE E) ∣ o - 1) : (p : LocalLiftingRing.OE E) ^ (0 + 2) ∣ o ^ p - 1 := by
  have := dvd_sub_pow_of_dvd_sub ho 1
  simpa using this

theorem cc_mul {o o' : LocalLiftingRing.OE E} (ho : (p : LocalLiftingRing.OE E) ∣ o - 1) (ho' : (p : LocalLiftingRing.OE E) ∣ o' - 1) :
    cc h (o * o') = cc h o + cc h o' := by
  rw [cc, cc, cc, mul_pow, IntegralExponentialPower.logDivPPow_mul h E (p2_dvd ho) (p2_dvd ho')]

variable {q : A.R} (hq : q ∈ maximalIdeal A.R) (σ' : A.R)

def xU (o : LocalLiftingRing.OE E) : A.Rˣ :=
  ⟨PadicExponentialSeries.ser (p_mem_maximalIdeal₂ A) q (σ' * algebraMap (LocalLiftingRing.OE E) A.R (cc h o)),
    PadicExponentialSeries.ser (p_mem_maximalIdeal₂ A) q (-(σ' * algebraMap (LocalLiftingRing.OE E) A.R (cc h o))),
    PadicExponentialSeries.ser_neg A.complete (p_mem_maximalIdeal₂ A) hq _, by rw [mul_comm]; exact PadicExponentialSeries.ser_neg A.complete (p_mem_maximalIdeal₂ A) hq _⟩

theorem powerUnit_mul {o o' : LocalLiftingRing.OE E} (ho : (p : LocalLiftingRing.OE E) ∣ o - 1) (ho' : (p : LocalLiftingRing.OE E) ∣ o' - 1) :
    xU h A hq σ' (o * o') = xU h A hq σ' o * xU h A hq σ' o' := by
  refine Units.ext ?_
  show PadicExponentialSeries.ser (p_mem_maximalIdeal₂ A) q _ = PadicExponentialSeries.ser (p_mem_maximalIdeal₂ A) q _ * PadicExponentialSeries.ser (p_mem_maximalIdeal₂ A) q _
  rw [cc_mul h ho ho', map_add, mul_add, PadicExponentialSeries.ser_add A.complete (p_mem_maximalIdeal₂ A) hq]

theorem powerUnit_one : xU h A hq σ' 1 = 1 := by
  have e := powerUnit_mul h A hq σ' (o := 1) (o' := 1) (by simp) (by simp)
  rw [one_mul] at e
  exact mul_eq_left.1 e.symm

theorem dvd_powerUnit_sub_one (o : LocalLiftingRing.OE E) :
    q * ((p : A.R) * (σ' * algebraMap (LocalLiftingRing.OE E) A.R (cc h o))) ∣ ((xU h A hq σ' o : A.Rˣ) : A.R) - 1 :=
  PadicExponentialSeries.ser_dvd A.complete (p_mem_maximalIdeal₂ A) hq _

theorem powerUnit_sub_one_mem_maximalIdeal_pow {o : LocalLiftingRing.OE E} {K : ℕ} (ho : (p : LocalLiftingRing.OE E) ^ (K + 2) ∣ o - 1) :
    ((xU h A hq σ' o : A.Rˣ) : A.R) - 1 ∈ maximalIdeal A.R ^ K := by
  have hop : (p : LocalLiftingRing.OE E) ^ (K + 2) ∣ o ^ p - 1 := ho.trans (sub_one_dvd_pow_sub_one o p)
  have h2 : (p : LocalLiftingRing.OE E) ^ 2 ∣ o ^ p - 1 := (pow_dvd_pow _ (by omega)).trans hop
  have hl := PadicLogarithmUnits.p_pow_dvd_principalUnitLog h E h2 hop
  rw [IntegralExponentialPower.log_eq_prime_pow_mul_qd h E (a := 0) h2, zero_add, pow_add, mul_comm ((p : LocalLiftingRing.OE E) ^ K)] at hl
  have hc : (p : LocalLiftingRing.OE E) ^ K ∣ cc h o := (mul_dvd_mul_iff_left (IntegralExponentialPower.p_ne (E := E) 2)).1 hl
  have hc' := map_dvd (algebraMap (LocalLiftingRing.OE E) A.R) hc
  rw [map_pow, map_natCast] at hc'
  exact Ideal.mem_of_dvd _ ((dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hc' _) _) _).trans
    (dvd_powerUnit_sub_one h A hq σ' o)) (Ideal.pow_mem_pow (p_mem_maximalIdeal₂ A) K)

theorem powerUnit_pow_prime (o : LocalLiftingRing.OE E) : xU h A hq σ' o ^ p = IntegralExponentialPower.pw h A 0 (q * σ') (o ^ p) := by
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val, IntegralExponentialPower.pw, ExponentialUnitDerivation.coe_expUnit₃, mul_assoc]
  show PadicExponentialSeries.ser (p_mem_maximalIdeal₂ A) q _ ^ p = _
  rw [← PadicExponentialSeries.ser_nat A.complete (p_mem_maximalIdeal₂ A) hq, PadicExponentialSeries.ser_p]
  rfl

omit [FiniteDimensional ℚ_[p] E] in
theorem der_pow {d : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E} {D : A.R →ₗ[LocalLiftingRing.OE E] Qp p} (hD : DerAt d D) (a : A.R) :
    ∀ n : ℕ, D (a ^ (n + 1)) = ((n + 1 : ℕ) : Qp p) * (d a : Qp p) ^ n * D a
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ a (n + 1), hD, der_pow hD a n, map_pow]
    push_cast
    ring

theorem derivation_powerUnit_eq_zero (o : LocalLiftingRing.OE E) (d : A.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (D : A.R →ₗ[LocalLiftingRing.OE E] Qp p) (hD : DerAt d D)
    (hσ : D (q * σ') = 0) : D ((xU h A hq σ' o : A.Rˣ) : A.R) = 0 := by
  have e := IntegralExponentialPower.derivation_pw_eq_zero h A 0 (q * σ') (o ^ p) d D hD hσ
  have p1 : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_le
  rw [← powerUnit_pow_prime h A hq σ', Units.val_pow_eq_pow_val] at e
  replace e : D (((xU h A hq σ' o : A.Rˣ) : A.R) ^ (p - 1 + 1)) = 0 := by rw [p1]; exact e
  rw [der_pow A hD, p1] at e
  refine (mul_eq_zero.1 e).resolve_left (mul_ne_zero (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) (pow_ne_zero _ fun h0 => ?_))
  have hu := (Units.isUnit (xU h A hq σ' o)).map d
  exact not_isUnit_zero (by rwa [show d _ = 0 from Subtype.ext h0] at hu)

omit [FiniteDimensional ℚ_[p] E] in
theorem root_one (hp2 : p ≠ 2) {r : Qp p} (hr : r ^ p = 1) (hd : ‖r - 1‖ ≤ ‖(p : Qp p)‖) : r = 1 := by
  by_contra hne
  have hP : (Fact.out : p.Prime) = (Fact.out : p.Prime) := rfl
  have prim : IsPrimitiveRoot r p :=
    IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime hr hne)
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).one_le).symm⟩
  have hn2 : 2 ≤ n := by have := (Fact.out : p.Prime).two_le; omega
  have pn0 : 0 < ‖(p : Qp p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have r1 : ‖r‖ ≤ 1 := by
    refine ((pow_le_one_iff_of_nonneg (norm_nonneg _) (Fact.out : p.Prime).ne_zero).1 ?_)
    rw [← norm_pow, hr, norm_one]
  have bound : ∀ k, ‖1 - r ^ (k + 1)‖ ≤ ‖(p : Qp p)‖ := by
    intro k
    induction k with
    | zero => simpa [norm_sub_rev] using hd
    | succ k ih =>
      have e : 1 - r ^ (k + 1 + 1) = (1 - r ^ (k + 1)) + r ^ (k + 1) * (1 - r) := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih ?_)
      rw [norm_mul, norm_sub_rev 1 r, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) r1)).trans hd
  have hprod := IsPrimitiveRoot.prod_one_sub_pow_eq_order (n := n) (μ := r) (hn ▸ prim)
  have hle : ‖(p : Qp p)‖ ≤ ‖(p : Qp p)‖ ^ n := by
    calc ‖(p : Qp p)‖ = ‖∏ k ∈ Finset.range n, (1 - r ^ (k + 1))‖ := by rw [hprod]; norm_cast; rw [← hn]
      _ ≤ ∏ _k ∈ Finset.range n, ‖(p : Qp p)‖ := by
          rw [norm_prod]; exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k _ => bound k
      _ = _ := by simp
  exact absurd hle (not_le.2 (pow_lt_self_of_lt_one₀ pn0 DefiniteUnitaryGroup.norm_prime_lt_one₇ hn2))

theorem powerUnit_at_point_eq_zpow (hp2 : p ≠ 2) {o : LocalLiftingRing.OE E} (ho : (p : LocalLiftingRing.OE E) ∣ o - 1) {E' : PadicCoeffField p} (x : A.R →+* PadicHodge.OE E')
    (hx : IsIdentityOnIntegers x) (n : ℤ) (hσ : ((x (q * σ') : PadicHodge.OE E') : Qp p) = (n : Qp p)) :
    ((x ((xU h A hq σ' o : A.Rˣ) : A.R) : PadicHodge.OE E') : Qp p) = (o : Qp p) ^ n := by
  have e := IntegralExponentialPower.point_fractionalPow_eq_zpow h A (a := 0) (q * σ') (p2_dvd ho) x hx n (by rw [hσ, pow_zero, one_mul])
  rw [← powerUnit_pow_prime h A hq σ', Units.val_pow_eq_pow_val, map_pow, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow] at e
  set v := ((x ((xU h A hq σ' o : A.Rˣ) : A.R) : PadicHodge.OE E') : Qp p) with hv
  have ole : ‖(o : Qp p)‖ ≤ 1 := (AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 o.2.2)
  have pn1 : ‖(p : Qp p)‖ < 1 := DefiniteUnitaryGroup.norm_prime_lt_one₇
  have o1 : ‖(o : Qp p) - 1‖ ≤ ‖(p : Qp p)‖ := by
    obtain ⟨w, hw⟩ := ho
    have := congrArg (fun y : LocalLiftingRing.OE E => (y : Qp p)) hw
    simp only [AddSubgroupClass.coe_sub, Subring.coe_mul, OneMemClass.coe_one, SubringClass.coe_natCast] at this
    rw [this, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 w.2.2)
  have on : ‖(o : Qp p)‖ = 1 := by
    have hlt : ‖(o : Qp p) - 1‖ < ‖(1 : Qp p)‖ := by rw [norm_one]; exact o1.trans_lt pn1
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
    rw [sub_add_cancel, max_eq_right hlt.le, norm_one] at this
    exact this
  have v1 : ‖v - 1‖ ≤ ‖(p : Qp p)‖ := by
    obtain ⟨w, hw⟩ := dvd_powerUnit_sub_one h A hq σ' o
    have e2 : v - 1 = (p : Qp p) * ((x (q * (σ' * algebraMap (LocalLiftingRing.OE E) A.R (cc h o)) * w) : PadicHodge.OE E') : Qp p) := by
      rw [hv, ← sub_add_cancel ((xU h A hq σ' o : A.Rˣ) : A.R) 1, hw]
      simp only [map_add, map_mul, map_one, map_natCast]
      push_cast
      ring
    rw [e2, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (x _).2.2
  have on' : ‖(o : Qp p) ^ n‖ = 1 := by rw [norm_zpow, on, one_zpow]
  have on1 : ‖(o : Qp p) ^ n - 1‖ ≤ ‖(p : Qp p)‖ := by
    have nat : ∀ m : ℕ, ‖(o : Qp p) ^ m - 1‖ ≤ ‖(p : Qp p)‖ := fun m => by
      rw [← geom_sum_mul, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans o1
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
        rw [norm_pow, on, one_pow]
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · simpa using nat m
    · rw [zpow_neg, zpow_natCast]
      have hne : (o : Qp p) ^ m ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.1 (by rw [on]; exact one_ne_zero))
      rw [show ((o : Qp p) ^ m)⁻¹ - 1 = -(((o : Qp p) ^ m)⁻¹ * ((o : Qp p) ^ m - 1)) by field_simp; ring, norm_neg, norm_mul,
        norm_inv, norm_pow, on, one_pow, inv_one, one_mul]
      exact nat m
  have on0 : (o : Qp p) ^ n ≠ 0 := norm_ne_zero_iff.1 (by rw [on']; exact one_ne_zero)
  have r := root_one hp2 (r := v / (o : Qp p) ^ n) ?_ ?_
  · exact (div_eq_one_iff_eq on0).1 r
  · rw [div_pow, e, ← zpow_natCast, ← zpow_mul, ← zpow_natCast ((o : Qp p) ^ n), ← zpow_mul, mul_comm (p : ℤ) n, div_self]
    exact zpow_ne_zero _ (norm_ne_zero_iff.1 (by rw [on]; exact one_ne_zero))
  · rw [div_sub_one on0, norm_div, on', div_one, show v - (o : Qp p) ^ n = (v - 1) + -((o : Qp p) ^ n - 1) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le v1 (by rwa [norm_neg]))

end ArtinAllFieldsProofs.CrystallineUnitCharacters
