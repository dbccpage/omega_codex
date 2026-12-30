import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LPolynomialDivisibility.ExceptionalSet

noncomputable section

namespace PadicSections
namespace G
namespace SUnitExceptionalSet

open KummerReductionSourceData HE

theorem exists_pow_pow_eq_self_of_pow_eq_one_coprime {L : Type} [Field L] {p M : ℕ} (hM : 1 ≤ M) (hc : Nat.Coprime M p) {x : L}
    (hx : x ^ M = 1) : ∃ r, 1 ≤ r ∧ x ^ (p ^ r) = x := by
  refine ⟨M.totient, Nat.totient_pos.2 (by omega), ?_⟩
  have h1 : p ^ M.totient ≡ 1 [MOD M] := Nat.ModEq.pow_totient hc.symm
  rw [pow_eq_pow_mod _ hx, h1, ← pow_eq_pow_mod _ hx, pow_one]

theorem mem_kSet_of_pow_eq_one_of_coprime {C : Type} [Field C] {p M : ℕ} (hM : 1 ≤ M) (hc : Nat.Coprime M p)
    {x : Cl C} (hx : x ^ M = 1) : x ∈ kSet (K := C) p := exists_pow_pow_eq_self_of_pow_eq_one_coprime hM hc hx

theorem pow_eq_pow_zmod_val_mul_pow_div_pow {L : Type} [CommMonoid L] (N : ℕ) [NeZero N] (x : L) (E : ℕ) :
    x ^ E = x ^ ((E : ZMod N).val) * (x ^ (E / N)) ^ N := by
  rw [ZMod.val_natCast, ← pow_mul, ← pow_add, mul_comm (E / N) N, Nat.mod_add_div]

theorem prod_pow_eq_prod_pow_zmod_val_mul_pow {L : Type} [CommMonoid L] (N : ℕ) [NeZero N] {ι : Type} [Fintype ι]
    (x : ι → L) (E : ι → ℕ) :
    ∏ i, x i ^ E i = (∏ i, x i ^ ((E i : ZMod N).val)) * (∏ i, x i ^ (E i / N)) ^ N := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => pow_eq_pow_zmod_val_mul_pow_div_pow N (x i) (E i)

theorem char_dvd_natCard_finite_field (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p] :
    p ∣ Nat.card k := by
  letI := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  exact (CharP.cast_eq_zero_iff k p _).1 (FiniteField.cast_card_eq_zero k)

theorem coprime_pow_sub_one_of_prime_dvd (p : ℕ) [hp : Fact p.Prime] (q n : ℕ) (hq1 : 1 ≤ q) (hq : p ∣ q) (hn : 1 ≤ n) :
    Nat.Coprime (q ^ n - 1) p := by
  have hqn : p ∣ q ^ n := dvd_pow hq (by omega)
  have hpos : 1 ≤ q ^ n := Nat.one_le_pow _ _ hq1
  refine (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h => ?_))
  have : p ∣ q ^ n - (q ^ n - 1) := Nat.dvd_sub hqn h
  rw [Nat.sub_sub_self hpos] at this
  exact hp.out.one_lt.ne' (Nat.dvd_one.1 this)

theorem prod_pow_eq_ba_mul_pow {K : Type} [Field K] (X : Src K) (n : ℕ) [NeZero (qq X ^ n - 1)]
    (hh : ∀ i, X.h i ≠ 0) (a : Fin 3 → ZMod (qq X ^ n - 1)) :
    ∃ R : K, R ≠ 0 ∧ ∏ w, (algebraMap X.k K (X.cw w) *
      (∏ jj : Fin X.J, X.h (Sum.inl (jj, w)) ^ (qq X ^ (X.la jj n).val)) *
        ∏ i : Fin X.t, X.h (Sum.inr i) ^ (X.s i w n).val) ^ (a w).val =
      ba X n a * R ^ (qq X ^ n - 1) := by
  let E1 : Fin X.J → Fin 3 → ℕ := fun jj w => qq X ^ (X.la jj n).val * (a w).val
  let E2 : Fin X.t → ℕ := fun i => ∑ w, (X.s i w n).val * (a w).val
  have hx1 : ∀ jj w, (xa X n a (Sum.inl (jj, w))).val = ((E1 jj w : ℕ) : ZMod (qq X ^ n - 1)).val := by
    intro jj w
    congr 1
    simp only [xa, E1]
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hx2 : ∀ i, (xa X n a (Sum.inr i)).val = ((E2 i : ℕ) : ZMod (qq X ^ n - 1)).val := by
    intro i
    congr 1
    simp only [xa, E2]
    push_cast
    simp only [ZMod.natCast_zmod_val]
  have L : ∏ w, (algebraMap X.k K (X.cw w) *
      (∏ jj : Fin X.J, X.h (Sum.inl (jj, w)) ^ (qq X ^ (X.la jj n).val)) *
        ∏ i : Fin X.t, X.h (Sum.inr i) ^ (X.s i w n).val) ^ (a w).val =
      (∏ w, algebraMap X.k K (X.cw w) ^ (a w).val) *
        (∏ jj, ∏ w, X.h (Sum.inl (jj, w)) ^ E1 jj w) * ∏ i, X.h (Sum.inr i) ^ E2 i := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow, ← pow_mul]
    congr 1
    · congr 1
      exact Finset.prod_comm
    · rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_pow_eq_pow_sum]
  have M1 : ∏ jj, ∏ w, X.h (Sum.inl (jj, w)) ^ E1 jj w =
      (∏ jj, ∏ w, X.h (Sum.inl (jj, w)) ^ (xa X n a (Sum.inl (jj, w))).val) *
        (∏ jj, ∏ w, X.h (Sum.inl (jj, w)) ^ (E1 jj w / (qq X ^ n - 1))) ^ (qq X ^ n - 1) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun jj _ => ?_
    rw [prod_pow_eq_prod_pow_zmod_val_mul_pow (qq X ^ n - 1)]
    simp only [hx1]
  have M2 : ∏ i, X.h (Sum.inr i) ^ E2 i =
      (∏ i, X.h (Sum.inr i) ^ (xa X n a (Sum.inr i)).val) *
        (∏ i, X.h (Sum.inr i) ^ (E2 i / (qq X ^ n - 1))) ^ (qq X ^ n - 1) := by
    rw [prod_pow_eq_prod_pow_zmod_val_mul_pow (qq X ^ n - 1)]
    simp only [hx2]
  refine ⟨(∏ jj, ∏ w, X.h (Sum.inl (jj, w)) ^ (E1 jj w / (qq X ^ n - 1))) * ∏ i, X.h (Sum.inr i) ^ (E2 i / (qq X ^ n - 1)),
    ?_, ?_⟩
  · refine mul_ne_zero ?_ ?_
    · exact Finset.prod_ne_zero_iff.2 fun jj _ => Finset.prod_ne_zero_iff.2 fun w _ =>
        pow_ne_zero _ (hh _)
    · exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hh _)
  rw [L, M1, M2, ba, Fintype.prod_sum_type, Fintype.prod_prod_type]
  ring

def BranchRationalFunctions {F : Type} [Field F] (c : F) : Fin 3 → RatFunc F :=
  ![RatFunc.X, RatFunc.X - 1, RatFunc.X - RatFunc.C c]

theorem branchRationalFunctions_eq {F : Type} [Field F] (c : F) (w : Fin 3) :
    fF c w = algebraMap (RatFunc F) (Cl (RatFunc F)) (BranchRationalFunctions c w) := by
  fin_cases w
  · simp [fF, ratFuncVariableInClosure, BranchRationalFunctions]
  · simp [fF, ratFuncVariableInClosure, BranchRationalFunctions]
  · simp only [fF, ratFuncVariableInClosure, BranchRationalFunctions]
    simp only [Fin.reduceFinMk, Matrix.cons_val, map_sub]
    rw [IsScalarTower.algebraMap_apply F (RatFunc F) (Cl (RatFunc F)), RatFunc.algebraMap_eq_C]

theorem branchRationalFunctions_ne {F : Type} [Field F] (c : F) (w : Fin 3) : BranchRationalFunctions c w ≠ 0 := by
  have h : ∀ a : F, (RatFunc.X - RatFunc.C a : RatFunc F) ≠ 0 := fun a => by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial F) (RatFunc F))).2
      (Polynomial.X_sub_C_ne_zero a)
  fin_cases w
  · simpa [BranchRationalFunctions] using RatFunc.X_ne_zero
  · simpa [BranchRationalFunctions] using h 1
  · simpa [BranchRationalFunctions] using h c

theorem constIso_map_pow_of_pow_eq_one {C D : Type} [Field C] [Field D] {p N : ℕ} (hN : 1 ≤ N) (hc : Nat.Coprime N p)
    {j : Cl C → Cl D} (hj : ConstIso p j) {x : Cl C} (hx : x ^ N = 1) (k : ℕ) :
    j (x ^ k) = j x ^ k := by
  induction k with
  | zero => simpa using hj.2.1
  | succ k ih =>
    have h1 : x ^ k ∈ kSet (K := C) p := mem_kSet_of_pow_eq_one_of_coprime hN hc (by rw [← pow_mul, mul_comm, pow_mul, hx, one_pow])
    have h2 : x ∈ kSet (K := C) p := mem_kSet_of_pow_eq_one_of_coprime hN hc hx
    rw [pow_succ, (hj.2.2 _ h1 _ h2).2, ih, pow_succ]

end SUnitExceptionalSet
end G
end PadicSections
