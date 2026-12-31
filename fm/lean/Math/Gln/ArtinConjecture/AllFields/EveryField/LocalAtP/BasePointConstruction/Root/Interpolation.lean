import Mathlib.RingTheory.PowerSeries.Binomial
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.Algebra.Polynomial.BigOperators
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open PowerSeries

variable {p : ℕ} [Fact p.Prime]

theorem coeff_binom_sub_one_pow_of_lt {A : Type} [CommRing A] [Algebra ℤ_[p] A] (b : ℤ_[p]) {m j : ℕ} (h : m < j) :
    coeff m ((binomialSeries A b - 1) ^ j) = 0 := by
  obtain ⟨g, hg⟩ : X ∣ binomialSeries A b - 1 := by
    rw [PowerSeries.X_dvd_iff]; simp [binomialSeries_constantCoeff]
  rw [hg, mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

theorem binom_comp_nat (b : ℤ_[p]) (a m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), Ring.choose (a : ℤ_[p]) j * coeff m ((binomialSeries ℤ_[p] b - 1) ^ j) =
      Ring.choose ((a : ℤ_[p]) * b) m := by
  have hpow : binomialSeries ℤ_[p] ((a : ℤ_[p]) * b) = (binomialSeries ℤ_[p] b) ^ a := by
    induction a with
    | zero => simp [binomialSeries_zero]
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, binomialSeries_add, ih, pow_succ]
  have hexp : (binomialSeries ℤ_[p] b) ^ a = ∑ j ∈ Finset.range (a + 1),
      ((binomialSeries ℤ_[p] b - 1) ^ j * (a.choose j : ℤ_[p]⟦X⟧)) := by
    conv_lhs => rw [show binomialSeries ℤ_[p] b = (binomialSeries ℤ_[p] b - 1) + 1 by ring]
    rw [add_pow]; simp
  have key := congrArg (coeff m) (hpow.trans hexp)
  rw [binomialSeries_coeff, smul_eq_mul, mul_one, map_sum] at key
  rw [key]
  have hterm (j : ℕ) : coeff m ((binomialSeries ℤ_[p] b - 1) ^ j * (a.choose j : ℤ_[p]⟦X⟧)) =
      Ring.choose (a : ℤ_[p]) j * coeff m ((binomialSeries ℤ_[p] b - 1) ^ j) := by
    rw [Ring.choose_natCast, ← map_natCast (C (R := ℤ_[p])), PowerSeries.coeff_mul_C, mul_comm]
  simp_rw [hterm]
  calc _ = ∑ j ∈ Finset.range (max (m + 1) (a + 1)),
        Ring.choose (a : ℤ_[p]) j * coeff m ((binomialSeries ℤ_[p] b - 1) ^ j) :=
      Finset.sum_subset (Finset.range_subset_range.2 (le_max_left _ _)) fun j _ hj => by
        simp only [Finset.mem_range, not_lt] at hj
        rw [coeff_binom_sub_one_pow_of_lt b (by omega), mul_zero]
    _ = _ := (Finset.sum_subset (Finset.range_subset_range.2 (le_max_right _ _)) fun j _ hj => by
        simp only [Finset.mem_range, not_lt] at hj
        rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]).symm

theorem dp_eval (r : ℤ_[p]) (j : ℕ) :
    ((descPochhammer ℤ j).map (Int.castRingHom ℤ_[p])).eval r = (j.factorial : ℤ_[p]) * Ring.choose r j := by
  rw [← algebraMap_int_eq, Polynomial.eval_map_algebraMap, Polynomial.aeval_eq_smeval,
    Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]

theorem binom_comp_coeff (a b : ℤ_[p]) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), Ring.choose a j * coeff m ((binomialSeries ℤ_[p] b - 1) ^ j) =
      Ring.choose (a * b) m := by
  let dP : ℕ → Polynomial ℤ_[p] := fun j => (descPochhammer ℤ j).map (Int.castRingHom ℤ_[p])
  let P : Polynomial ℤ_[p] := ∑ j ∈ Finset.range (m + 1),
    Polynomial.C (coeff m ((binomialSeries ℤ_[p] b - 1) ^ j) * ((m.factorial / j.factorial : ℕ) : ℤ_[p])) * dP j
  let Q : Polynomial ℤ_[p] := (dP m).comp (Polynomial.C b * Polynomial.X)
  have hP (r : ℤ_[p]) : P.eval r = (m.factorial : ℤ_[p]) *
      ∑ j ∈ Finset.range (m + 1), Ring.choose r j * coeff m ((binomialSeries ℤ_[p] b - 1) ^ j) := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, dP, dp_eval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j.factorial ∣ m.factorial := Nat.factorial_dvd_factorial (by simpa [Nat.lt_succ_iff] using hj)
    have : ((m.factorial / j.factorial : ℕ) : ℤ_[p]) * (j.factorial : ℤ_[p]) = m.factorial := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hj']
    calc _ = coeff m ((binomialSeries ℤ_[p] b - 1) ^ j) * (((m.factorial / j.factorial : ℕ) : ℤ_[p]) *
          (j.factorial : ℤ_[p])) * Ring.choose r j := by ring
      _ = _ := by rw [this]; ring
  have hQ (r : ℤ_[p]) : Q.eval r = (m.factorial : ℤ_[p]) * Ring.choose (r * b) m := by
    simp only [Q, dP, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, dp_eval]
    rw [mul_comm b r]
  have hPQ : P = Q := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => (n : ℤ_[p])) Nat.cast_injective fun n => ?_)
    simp only [Set.mem_ofPred_eq, hP, hQ, binom_comp_nat]
  have := congrArg (Polynomial.eval a) hPQ
  rw [hP, hQ] at this
  exact mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero m) this


variable {k : Type} [CommRing k]

theorem hasSubst_binom_sub_one (φ : ℤ_[p] →+* k) (b : ℤ_[p]) :
    HasSubst ((binomialSeries ℤ_[p] b).map φ - 1) :=
  HasSubst.of_constantCoeff_zero (by
    change PowerSeries.constantCoeff _ = 0
    have : PowerSeries.constantCoeff ((binomialSeries ℤ_[p] b).map φ) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_map, binomialSeries_coeff]; simp
    simp [this])

theorem binom_map_comp (φ : ℤ_[p] →+* k) (a b : ℤ_[p]) :
    PowerSeries.subst ((binomialSeries ℤ_[p] b).map φ - 1) ((binomialSeries ℤ_[p] a).map φ) =
      (binomialSeries ℤ_[p] (a * b)).map φ := by
  have hA := hasSubst_binom_sub_one φ b
  have hAm : (binomialSeries ℤ_[p] b).map φ - 1 = (binomialSeries ℤ_[p] b - 1).map φ := by simp
  ext m
  rw [PowerSeries.coeff_subst' hA, coeff_map, binomialSeries_coeff, smul_eq_mul, mul_one, ← binom_comp_coeff,
    map_sum, finsum_eq_sum_of_support_subset (s := Finset.range (m + 1))]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_map, binomialSeries_coeff, smul_eq_mul, smul_eq_mul, mul_one, hAm, ← map_pow, coeff_map, map_mul]
  · intro j hj
    simp only [Function.mem_support, ne_eq] at hj
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hc
    apply hj
    rw [hAm, ← map_pow]
    simp only [coeff_map, coeff_binom_sub_one_pow_of_lt (A := ℤ_[p]) b (show m < j by omega), map_zero, smul_zero]

theorem binom_subst_comp (φ : ℤ_[p] →+* k) (a b : ℤ_[p]) {τ : Type} {f : MvPowerSeries τ k}
    (hf : MvPowerSeries.constantCoeff f = 0) :
    PowerSeries.subst (PowerSeries.subst f ((binomialSeries ℤ_[p] b).map φ) - 1) ((binomialSeries ℤ_[p] a).map φ) =
      PowerSeries.subst f ((binomialSeries ℤ_[p] (a * b)).map φ) := by
  have hfs : HasSubst f := HasSubst.of_constantCoeff_zero hf
  have e1 : PowerSeries.subst f ((binomialSeries ℤ_[p] b).map φ - 1) =
      PowerSeries.subst f ((binomialSeries ℤ_[p] b).map φ) - 1 := by
    rw [← PowerSeries.coe_substAlgHom hfs, map_sub, map_one]
  rw [← e1, ← PowerSeries.subst_comp_subst_apply (hasSubst_binom_sub_one φ b) hfs, binom_map_comp]

theorem binom_subst_zero (φ : ℤ_[p] →+* k) {τ : Type} (f : MvPowerSeries τ k) (hf : MvPowerSeries.constantCoeff f = 0) :
    PowerSeries.subst f ((binomialSeries ℤ_[p] (0 : ℤ_[p])).map φ) = 1 := by
  rw [binomialSeries_zero, map_one, ← PowerSeries.coe_substAlgHom (HasSubst.of_constantCoeff_zero hf), map_one]

theorem constantCoeff_subst_of_zero {τ : Type} {f : MvPowerSeries τ k} (hf : MvPowerSeries.constantCoeff f = 0)
    (h : PowerSeries k) : MvPowerSeries.constantCoeff (PowerSeries.subst f h) = PowerSeries.constantCoeff h := by
  rw [PowerSeries.constantCoeff_subst (HasSubst.of_constantCoeff_zero hf), finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [map_pow, hf, zero_pow hd, smul_zero]

theorem binom_subst_sub_one (φ : ℤ_[p] →+* k) (a : ℤ_[p]) {τ : Type} {f : MvPowerSeries τ k}
    (hf : MvPowerSeries.constantCoeff f = 0) : ∃ w : MvPowerSeries τ k, MvPowerSeries.constantCoeff w = φ a ∧
      PowerSeries.subst f ((binomialSeries ℤ_[p] a).map φ) - 1 = f * w := by
  have hfs : HasSubst f := HasSubst.of_constantCoeff_zero hf
  obtain ⟨h, hh⟩ : X ∣ (binomialSeries ℤ_[p] a).map φ - 1 := by
    rw [PowerSeries.X_dvd_iff, map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_map,
      binomialSeries_coeff]; simp
  refine ⟨PowerSeries.subst f h, ?_, ?_⟩
  · rw [constantCoeff_subst_of_zero hf, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have := congrArg (coeff 1) hh
    rw [PowerSeries.coeff_succ_X_mul, map_sub, coeff_map, binomialSeries_coeff, coeff_one] at this
    simpa using this.symm
  · have e : PowerSeries.subst f ((binomialSeries ℤ_[p] a).map φ - 1) =
        PowerSeries.subst f ((binomialSeries ℤ_[p] a).map φ) - 1 := by
      rw [← PowerSeries.coe_substAlgHom hfs, map_sub, map_one]
    rw [← e, hh, ← PowerSeries.coe_substAlgHom hfs, map_mul, PowerSeries.coe_substAlgHom hfs, PowerSeries.subst_X hfs]

theorem binom_subst_pow_char [CharP k p] (φ : ℤ_[p] →+* k) (j : ℕ) {τ : Type} {f : MvPowerSeries τ k}
    (hf : MvPowerSeries.constantCoeff f = 0) :
    PowerSeries.subst f ((binomialSeries ℤ_[p] ((p : ℤ_[p]) ^ j)).map φ) = 1 + f ^ (p ^ j) := by
  have hfs : HasSubst f := HasSubst.of_constantCoeff_zero hf
  have : CharP (MvPowerSeries τ k) p :=
    charP_of_injective_algebraMap (MvPowerSeries.C_injective (σ := τ) (R := k)) p
  rw [show ((p : ℤ_[p]) ^ j) = ((p ^ j : ℕ) : ℤ_[p]) by push_cast; rfl, binomialSeries_nat, map_pow, map_add, map_one,
    map_X, ← PowerSeries.coe_substAlgHom hfs, map_pow, map_add, map_one, PowerSeries.coe_substAlgHom hfs,
    PowerSeries.subst_X hfs, add_pow_char_pow, one_pow]

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP

variable {k : Type} [CommRing k] [Nontrivial k] {m : ℕ}

def nodePoly (k : Type) [CommRing k] (m : ℕ) : Polynomial (MvPolynomial (Fin (m + 1)) k) :=
  ∏ j : Fin (m + 1), (Polynomial.X - Polynomial.C (MvPolynomial.X j))

theorem nodePoly_monic : (nodePoly k m).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _

theorem nodePoly_natDegree : (nodePoly k m).natDegree = m + 1 := by
  rw [nodePoly, Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
  simp [Polynomial.natDegree_X_sub_C]

theorem nodePoly_eval (x : Fin (m + 1)) : (nodePoly k m).eval (MvPolynomial.X x) = 0 := by
  rw [nodePoly, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp)

def nc (k : Type) [CommRing k] (m : ℕ) (i : Fin (m + 1)) : MvPolynomial (Fin (m + 1)) k := (nodePoly k m).coeff i.1

theorem X_pow_add_sum_nc_mul_eq_zero (x : Fin (m + 1)) :
    MvPolynomial.X x ^ (m + 1) + ∑ i : Fin (m + 1), nc k m i * MvPolynomial.X x ^ i.1 = 0 := by
  have h := (nodePoly_monic (k := k) (m := m)).as_sum
  rw [nodePoly_natDegree] at h
  have := congrArg (Polynomial.eval (MvPolynomial.X x)) h
  rw [nodePoly_eval] at this
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C] at this
  have e : ∑ i : Fin (m + 1), nc k m i * MvPolynomial.X x ^ i.1 =
      ∑ j ∈ Finset.range (m + 1), (nodePoly k m).coeff j * MvPolynomial.X x ^ j :=
    Fin.sum_univ_eq_sum_range (fun j => (nodePoly k m).coeff j * MvPolynomial.X x ^ j) (m + 1)
  rw [e]
  exact this.symm

theorem nc_isHomogeneous (i : Fin (m + 1)) : (nc k m i).IsHomogeneous (m + 1 - i.1) := by
  have hs : nodePoly k m = ((Finset.univ.val.map fun j : Fin (m + 1) => (MvPolynomial.X j : MvPolynomial _ k)).map
      fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [nodePoly, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  have hc : Multiset.card (Finset.univ.val.map fun j : Fin (m + 1) => (MvPolynomial.X j : MvPolynomial _ k)) = m + 1 := by
    simp
  rw [nc, hs, Multiset.prod_X_sub_C_coeff _ (by rw [hc]; omega), hc, ← MvPolynomial.esymm_eq_multiset_esymm]
  have hE : (MvPolynomial.esymm (Fin (m + 1)) k (m + 1 - i.1)).IsHomogeneous (m + 1 - i.1) := by
    unfold MvPolynomial.esymm
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun t ht => ?_
    have := MvPolynomial.IsHomogeneous.prod t (fun j => (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) k))
      (fun _ => 1) fun j _ => MvPolynomial.isHomogeneous_X k j
    simpa [(Finset.mem_powersetCard.1 ht).2] using this
  have := (MvPolynomial.isHomogeneous_C (Fin (m + 1)) ((-1 : k) ^ (m + 1 - i.1))).mul hE
  rw [zero_add] at this
  simpa using this

def rem (k : Type) [CommRing k] (m : ℕ) : ℕ → Fin (m + 1) → MvPolynomial (Fin (m + 1)) k
  | 0 => fun i => if i.1 = 0 then 1 else 0
  | M + 1 => fun i => (if h : i.1 = 0 then 0 else rem k m M ⟨i.1 - 1, by omega⟩) - rem k m M (Fin.last m) * nc k m i

theorem rem_eval (M : ℕ) (x : Fin (m + 1)) :
    ∑ i : Fin (m + 1), rem k m M i * MvPolynomial.X x ^ i.1 = MvPolynomial.X x ^ M := by
  induction M with
  | zero => simp [rem]
  | succ M ih =>
    have h1 : ∑ i : Fin (m + 1), rem k m (M + 1) i * MvPolynomial.X x ^ i.1 =
        ∑ i : Fin (m + 1), (if h : i.1 = 0 then 0 else rem k m M ⟨i.1 - 1, by omega⟩) * MvPolynomial.X x ^ i.1 -
          rem k m M (Fin.last m) * ∑ i : Fin (m + 1), nc k m i * MvPolynomial.X x ^ i.1 := by
      simp only [rem, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    have h2 : ∑ i : Fin (m + 1), (if h : i.1 = 0 then 0 else rem k m M ⟨i.1 - 1, by omega⟩) * MvPolynomial.X x ^ i.1 =
        MvPolynomial.X x * ∑ i : Fin m, rem k m M i.castSucc * MvPolynomial.X x ^ i.1 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceDIte, zero_mul, zero_add]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dif_neg (by simp)]
      have e : rem k m M ⟨(i.succ : Fin (m + 1)).1 - 1, by simp⟩ = rem k m M i.castSucc := by
        congr 1
      rw [e, Fin.val_succ, pow_succ]; ring
    rw [Fin.sum_univ_castSucc] at ih
    simp only [Fin.val_castSucc, Fin.val_last] at ih
    rw [h1, h2]
    linear_combination (MvPolynomial.X x) * ih - rem k m M (Fin.last m) * X_pow_add_sum_nc_mul_eq_zero (k := k) x

theorem rem_hom (M : ℕ) (i : Fin (m + 1)) :
    (rem k m M i).IsHomogeneous (M - i.1) ∧ (M < i.1 → rem k m M i = 0) := by
  induction M generalizing i with
  | zero =>
    by_cases h : i.1 = 0
    · simp [rem, h, MvPolynomial.isHomogeneous_one]
    · simp [rem, h, MvPolynomial.isHomogeneous_zero]
  | succ M ih =>
    have hlast := ih (Fin.last m)
    simp only [Fin.val_last] at hlast
    have hA : (if h : i.1 = 0 then 0 else rem k m M ⟨i.1 - 1, by omega⟩).IsHomogeneous (M + 1 - i.1) ∧
        (M + 1 < i.1 → (if h : i.1 = 0 then 0 else rem k m M ⟨i.1 - 1, by omega⟩) = 0) := by
      by_cases h : i.1 = 0
      · simp [h, MvPolynomial.isHomogeneous_zero]
      · rw [dif_neg h]
        have := ih ⟨i.1 - 1, by omega⟩
        simp only at this
        by_cases hl : M < i.1 - 1
        · rw [this.2 hl]; exact ⟨MvPolynomial.isHomogeneous_zero _ _ _, fun _ => rfl⟩
        · refine ⟨?_, fun h' => absurd h' (by omega)⟩
          convert this.1 using 1; omega
    have hB : (rem k m M (Fin.last m) * nc k m i).IsHomogeneous (M + 1 - i.1) ∧
        (M + 1 < i.1 → rem k m M (Fin.last m) * nc k m i = 0) := by
      by_cases hl : M < m
      · rw [hlast.2 hl, zero_mul]; exact ⟨MvPolynomial.isHomogeneous_zero _ _ _, fun _ => rfl⟩
      · refine ⟨?_, fun h' => absurd h' (by omega)⟩
        convert hlast.1.mul (nc_isHomogeneous (k := k) i) using 1
        have := i.2; omega
    refine ⟨hA.1.sub hB.1, fun h => ?_⟩
    show (if h : i.1 = 0 then 0 else rem k m M ⟨i.1 - 1, by omega⟩) - rem k m M (Fin.last m) * nc k m i = 0
    rw [hA.2 h, hB.2 h, sub_zero]

theorem rem_self (M : ℕ) (hM : M ≤ m) (i : Fin (m + 1)) : rem k m M i = if i.1 = M then 1 else 0 := by
  induction M generalizing i with
  | zero => rfl
  | succ M ih =>
    show (if h : i.1 = 0 then 0 else rem k m M ⟨i.1 - 1, by omega⟩) - rem k m M (Fin.last m) * nc k m i = _
    rw [ih (by omega) (Fin.last m), if_neg (by simp; omega), zero_mul, sub_zero]
    by_cases h : i.1 = 0
    · rw [dif_pos h, if_neg (by omega)]
    · rw [dif_neg h, ih (by omega)]
      simp only
      by_cases h' : i.1 = M + 1
      · rw [if_pos (by omega), if_pos h']
      · rw [if_neg (by omega), if_neg h']


def InterpolationCoefficient (G : PowerSeries k) (i : Fin (m + 1)) : MvPowerSeries (Fin (m + 1)) k :=
  fun α => PowerSeries.coeff (Finsupp.degree α + i.1) G * MvPolynomial.coeff α (rem k m (Finsupp.degree α + i.1) i)

omit [Nontrivial k] in
theorem coeff_Eint_eq_coeff_mul_coeff_rem (G : PowerSeries k) (i : Fin (m + 1)) (α : Fin (m + 1) →₀ ℕ) :
    MvPowerSeries.coeff α (InterpolationCoefficient G i) =
      PowerSeries.coeff (Finsupp.degree α + i.1) G * MvPolynomial.coeff α (rem k m (Finsupp.degree α + i.1) i) := rfl

theorem sum_Eint_mul_X_pow_eq_subst (G : PowerSeries k) (x : Fin (m + 1)) :
    ∑ i : Fin (m + 1), InterpolationCoefficient G i * MvPowerSeries.X x ^ i.1 =
      PowerSeries.subst (MvPowerSeries.X x : MvPowerSeries (Fin (m + 1)) k) G := by
  ext β
  have hX : PowerSeries.HasSubst (MvPowerSeries.X x : MvPowerSeries (Fin (m + 1)) k) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  rw [PowerSeries.coeff_subst hX, map_sum]
  have hL : ∀ i : Fin (m + 1), MvPowerSeries.coeff β (InterpolationCoefficient G i * MvPowerSeries.X x ^ i.1) =
      PowerSeries.coeff (Finsupp.degree β) G * (if Finsupp.single x i.1 ≤ β then
        MvPolynomial.coeff (β - Finsupp.single x i.1) (rem k m (Finsupp.degree β) i) else 0) := by
    intro i
    rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_mul_monomial]
    split_ifs with h
    · rw [coeff_Eint_eq_coeff_mul_coeff_rem, mul_one]
      have : Finsupp.degree (β - Finsupp.single x i.1) + i.1 = Finsupp.degree β := by
        have := map_add Finsupp.degree (β - Finsupp.single x i.1) (Finsupp.single x i.1)
        rw [tsub_add_cancel_of_le h, Finsupp.degree_single] at this; omega
      rw [this]
    · rw [mul_zero]
  simp_rw [hL]
  rw [← Finset.mul_sum]
  have hP : ∑ i : Fin (m + 1), (if Finsupp.single x i.1 ≤ β then
      MvPolynomial.coeff (β - Finsupp.single x i.1) (rem k m (Finsupp.degree β) i) else 0) =
      MvPolynomial.coeff β (MvPolynomial.X x ^ Finsupp.degree β) := by
    rw [← rem_eval (Finsupp.degree β) x, CompatibilityTheory.MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.X_pow_eq_monomial, CompatibilityTheory.MvPolynomial.coeff_mul_monomial']
    split_ifs <;> simp
  rw [hP, CompatibilityTheory.MvPolynomial.coeff_X_pow]
  simp_rw [MvPowerSeries.coeff_X_pow]
  by_cases hβ : Finsupp.single x (Finsupp.degree β) = β
  · rw [if_pos hβ, mul_one, finsum_eq_single _ (Finsupp.degree β)]
    · rw [if_pos hβ.symm, smul_eq_mul, mul_one]
    · intro d hd
      rw [if_neg, smul_zero]
      intro h; apply hd; rw [h, Finsupp.degree_single]
  · rw [if_neg hβ, mul_zero]
    symm
    refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
    rw [if_neg, smul_zero]
    intro h; apply hβ; rw [h, Finsupp.degree_single]

omit [Nontrivial k] in
theorem constantCoeff_subst_fam {σ τ : Type} [Finite σ] {u : σ → MvPowerSeries τ k}
    (hu : ∀ j, MvPowerSeries.constantCoeff (u j) = 0) (F : MvPowerSeries σ k) :
    MvPowerSeries.constantCoeff (MvPowerSeries.subst u F) = MvPowerSeries.constantCoeff F := by
  rw [MvPowerSeries.constantCoeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hu), finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [map_finsuppProd]
    obtain ⟨s, hs⟩ : ∃ s, d s ≠ 0 := by
      by_contra h; push Not at h; exact hd (Finsupp.ext h)
    rw [Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hs) (by rw [map_pow, hu, zero_pow hs]),
      smul_zero]

omit [Nontrivial k] in
theorem dec (F : MvPowerSeries (Fin (m + 1)) k) (hF : MvPowerSeries.constantCoeff F = 0) :
    ∃ Fj : Fin (m + 1) → MvPowerSeries (Fin (m + 1)) k, F = ∑ j, MvPowerSeries.X j * Fj j := by
  let Fj : Fin (m + 1) → MvPowerSeries (Fin (m + 1)) k := fun j α =>
    if ∀ l, l < j → α l = 0 then MvPowerSeries.coeff (α + Finsupp.single j 1) F else 0
  refine ⟨Fj, ?_⟩
  ext β
  rw [map_sum]
  have hterm : ∀ j, MvPowerSeries.coeff β (MvPowerSeries.X j * Fj j) =
      if 1 ≤ β j ∧ ∀ l, l < j → β l = 0 then MvPowerSeries.coeff β F else 0 := by
    intro j
    rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul, one_mul]
    by_cases h : Finsupp.single j 1 ≤ β
    · have hj : 1 ≤ β j := by simpa using h j
      rw [if_pos h]
      show (if ∀ l, l < j → (β - Finsupp.single j 1 : Fin (m + 1) →₀ ℕ) l = 0 then
        MvPowerSeries.coeff (β - Finsupp.single j 1 + Finsupp.single j 1) F else 0) = _
      have e : (∀ l, l < j → (β - Finsupp.single j 1 : Fin (m + 1) →₀ ℕ) l = 0) ↔ ∀ l, l < j → β l = 0 := by
        refine forall_congr' fun l => imp_congr_right fun hl => ?_
        rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (ne_of_lt hl).symm, Nat.sub_zero]
      rw [tsub_add_cancel_of_le h]
      simp only [e, hj, true_and]
    · rw [if_neg h, if_neg]
      rintro ⟨h1, _⟩
      apply h
      intro l
      by_cases hl : l = j
      · subst hl; simpa using h1
      · rw [Finsupp.single_apply, if_neg (Ne.symm hl)]; exact Nat.zero_le _
  simp_rw [hterm]
  by_cases hβ : β = 0
  · subst hβ
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hF]
    simp
  · obtain ⟨s, hs⟩ : ∃ s, β s ≠ 0 := by
      by_contra h; push Not at h; exact hβ (Finsupp.ext h)
    have hne : (Finset.univ.filter fun j => β j ≠ 0).Nonempty := ⟨s, by simp [hs]⟩
    set j0 := (Finset.univ.filter fun j => β j ≠ 0).min' hne
    have hj0 : β j0 ≠ 0 := by simpa using Finset.min'_mem _ hne
    have hmin : ∀ l, l < j0 → β l = 0 := by
      intro l hl
      by_contra h
      exact absurd (Finset.min'_le _ l (by simp [h])) (not_le.2 hl)
    rw [Finset.sum_eq_single j0]
    · rw [if_pos ⟨Nat.one_le_iff_ne_zero.2 hj0, hmin⟩]
    · intro j _ hj
      rw [if_neg]
      rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hj with h | h
      · exact absurd (Finset.min'_le _ j (by simp; omega)) (not_le.2 h)
      · exact hj0 (h2 j0 h)
    · simp

theorem interp_nodes {τ : Type} (G : PowerSeries k) (u : Fin (m + 1) → MvPowerSeries τ k)
    (hu : ∀ j, MvPowerSeries.constantCoeff (u j) = 0) :
    ∃ e : Fin (m + 1) → MvPowerSeries τ k, (∀ i, MvPowerSeries.constantCoeff (e i) = PowerSeries.coeff i.1 G) ∧
      (∀ i, PowerSeries.coeff i.1 G = 0 → ∀ δ : MvPowerSeries τ k, (∀ j, δ ∣ u j) → δ ∣ e i) ∧
      ∀ x, ∑ i : Fin (m + 1), e i * u x ^ i.1 = PowerSeries.subst (u x) G := by
  have hs : MvPowerSeries.HasSubst u := MvPowerSeries.hasSubst_of_constantCoeff_zero hu
  have hc0 : ∀ i : Fin (m + 1), MvPowerSeries.constantCoeff (InterpolationCoefficient G i) = PowerSeries.coeff i.1 G := by
    intro i
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_Eint_eq_coeff_mul_coeff_rem, map_zero, zero_add, rem_self i.1 (by omega)]
    simp
  refine ⟨fun i => MvPowerSeries.subst u (InterpolationCoefficient G i), fun i => ?_, fun i hi δ hδ => ?_, fun x => ?_⟩
  · rw [constantCoeff_subst_fam hu, hc0]
  · obtain ⟨Fj, hF⟩ := dec (InterpolationCoefficient G i) (by rw [hc0, hi])
    show δ ∣ MvPowerSeries.subst u (InterpolationCoefficient G i)
    rw [hF, ← MvPowerSeries.coe_substAlgHom hs, map_sum]
    refine Finset.dvd_sum fun j _ => ?_
    rw [map_mul, MvPowerSeries.coe_substAlgHom hs, MvPowerSeries.subst_X hs]
    exact (hδ j).mul_right _
  · have hX : PowerSeries.HasSubst (MvPowerSeries.X x : MvPowerSeries (Fin (m + 1)) k) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
    have := congrArg (MvPowerSeries.subst u) (sum_Eint_mul_X_pow_eq_subst G x)
    have hc : MvPowerSeries.subst u (PowerSeries.subst (MvPowerSeries.X x : MvPowerSeries (Fin (m + 1)) k) G) =
        PowerSeries.subst (u x) G := by
      show MvPowerSeries.subst u (MvPowerSeries.subst (fun _ : Unit => (MvPowerSeries.X x : MvPowerSeries (Fin (m + 1)) k)) G) =
        MvPowerSeries.subst (fun _ : Unit => u x) G
      rw [MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.hasSubst_of_constantCoeff_zero
        (a := fun _ : Unit => (MvPowerSeries.X x : MvPowerSeries (Fin (m + 1)) k)) fun _ => by simp) hs]
      simp only [MvPowerSeries.subst_X hs]
    rw [hc] at this
    rw [← this, ← MvPowerSeries.coe_substAlgHom hs, map_sum]
    simp only [map_mul, map_pow, MvPowerSeries.coe_substAlgHom hs, MvPowerSeries.subst_X hs]

end ArtinAllFieldsProofs.GrowthAtP
end
end
