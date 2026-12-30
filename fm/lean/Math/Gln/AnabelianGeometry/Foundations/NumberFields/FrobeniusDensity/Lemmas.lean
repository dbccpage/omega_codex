import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.FrobeniusConjugation

noncomputable section

namespace PadicSections
namespace G
namespace Nf0DfA

open Polynomial

theorem card_le_of_pow (k : Type) [Field k] (n : ℕ) (hn : 2 ≤ n) (h : ∀ z : k, z ^ n = z) :
    Nat.card k ≤ n := by
  classical
  have hP : (X ^ n - X : k[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero k (by omega)
  have hr : ∀ z : k, z ∈ (X ^ n - X : k[X]).roots := by
    intro z
    rw [mem_roots hP, IsRoot.def]
    simp [h z]
  have hfin : Finite k := by
    have := Polynomial.finite_setOfPred_isRoot hP
    rw [← Set.finite_univ_iff]
    refine this.subset fun z _ => ?_
    simpa [IsRoot.def] using (mem_roots hP).1 (hr z)
  have := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  calc Fintype.card k = (Finset.univ : Finset k).card := rfl
    _ ≤ (X ^ n - X : k[X]).roots.toFinset.card :=
        Finset.card_le_card fun z _ => Multiset.mem_toFinset.2 (hr z)
    _ ≤ (X ^ n - X : k[X]).roots.card := Multiset.toFinset_card_le _
    _ ≤ (X ^ n - X : k[X]).natDegree := Polynomial.card_roots' _
    _ ≤ n := by
        refine (natDegree_sub_le _ _).trans ?_
        simp only [natDegree_X_pow, natDegree_X]
        omega

theorem gen_of_order {G : Type} [Group G] (a b : G) (hb : b ∈ Subgroup.zpowers a)
    (ha : 0 < orderOf a) (hle : orderOf a ≤ orderOf b) : ∃ j : ℕ, 1 ≤ j ∧ a = b ^ j := by
  have hd : orderOf b ∣ orderOf a := orderOf_dvd_of_mem_zpowers hb
  have heq : orderOf b = orderOf a := le_antisymm (Nat.le_of_dvd ha hd) hle
  have hfa : IsOfFinOrder a := orderOf_pos_iff.1 ha
  have hfb : IsOfFinOrder b := orderOf_pos_iff.1 (heq ▸ ha)
  have hle' : Subgroup.zpowers b ≤ Subgroup.zpowers a := (Subgroup.zpowers_le).2 hb
  have : Finite (Subgroup.zpowers a) := hfa.finite_zpowers
  have hzeq : Subgroup.zpowers b = Subgroup.zpowers a :=
    Subgroup.eq_of_le_of_card_ge hle' (by rw [Nat.card_zpowers, Nat.card_zpowers, heq])
  have hab : a ∈ Subgroup.zpowers b := hzeq ▸ Subgroup.mem_zpowers a
  obtain ⟨j, hj⟩ := (hfb.mem_powers_iff_mem_zpowers).2 hab
  replace hj : b ^ j = a := hj
  by_cases hj0 : j = 0
  · refine ⟨orderOf b, orderOf_pos_iff.2 hfb, ?_⟩
    rw [pow_orderOf_eq_one, ← hj, hj0, pow_zero]
  · exact ⟨j, Nat.one_le_iff_ne_zero.2 hj0, hj.symm⟩

theorem pow_sub_lt {F : Type} [Field F] (u : ValuationSubring F) (a b : F) (ha : a ∈ u) (hb : b ∈ u)
    (hab : u.valuation (a - b) < 1) (n : ℕ) : u.valuation (a ^ n - b ^ n) < 1 := by
  rw [← geom_sum₂_mul, map_mul]
  have hc : (∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)) ∈ u :=
    sum_mem fun i _ => mul_mem (pow_mem ha _) (pow_mem hb _)
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((u.valuation_le_one_iff _).2 hc)) hab

theorem char_unique {F : Type} [Field F] (v : ValuationSubring F) (p q : ℕ) (hp : p.Prime)
    (hq : q.Prime) (hvp : v.valuation (p : F) < 1) (hvq : v.valuation (q : F) < 1) : p = q := by
  by_contra hne
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hg := Nat.gcd_eq_gcd_ab p q
  rw [hc] at hg
  have hg' : (1 : F) = (p : F) * (Nat.gcdA p q : F) + (q : F) * (Nat.gcdB p q : F) := by
    have := congrArg (Int.cast : ℤ → F) hg
    push_cast at this
    exact this
  have ha : v.valuation ((Nat.gcdA p q : ℤ) : F) ≤ 1 :=
    (v.valuation_le_one_iff _).mpr (intCast_mem v _)
  have hb : v.valuation ((Nat.gcdB p q : ℤ) : F) ≤ 1 :=
    (v.valuation_le_one_iff _).mpr (intCast_mem v _)
  have e1 : v.valuation ((p : F) * (Nat.gcdA p q : F)) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' ha) hvp
  have e2 : v.valuation ((q : F) * (Nat.gcdB p q : F)) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hb) hvq
  have := Valuation.map_add_lt v.valuation e1 e2
  rw [← hg', map_one] at this
  exact lt_irrefl _ this

variable {K : Type} [Field K]

theorem frob_iter (t : HE.GK K) (u : ValuationSubring (HE.Cl K)) (ht : HE.FrobAt t u) (k : ℕ) :
    ∀ y ∈ u, u.valuation ((t ^ k) y -
      y ^ (Nat.card (IsLocalRing.ResidueField (HE.below u)) ^ k)) < 1 := by
  set q := Nat.card (IsLocalRing.ResidueField (HE.below u))
  induction k with
  | zero => intro y _; simp
  | succ k ih =>
    intro y hy
    set e := (t ^ k) y - y ^ (q ^ k) with he
    have he1 : u.valuation e < 1 := ih y hy
    have h1 : (t ^ (k + 1)) y = t (y ^ (q ^ k)) + t e := by
      rw [pow_succ', AlgEquiv.mul_apply, ← map_add, he, add_sub_cancel]
    have hte : u.valuation (t e) < 1 := (FrobeniusConjugation₂.valuation_apply_lt_one_iff_of_stable u t ht.1 e).2 he1
    have hty : t y ∈ u := (ht.1 y).2 hy
    have hyq : y ^ q ∈ u := pow_mem hy q
    have h2 : u.valuation ((t y) ^ (q ^ k) - (y ^ q) ^ (q ^ k)) < 1 :=
      pow_sub_lt u _ _ hty hyq (ht.2 y hy) _
    have e3 : (t ^ (k + 1)) y - y ^ (q ^ (k + 1)) =
        ((t y) ^ (q ^ k) - (y ^ q) ^ (q ^ k)) + t e := by
      rw [h1, map_pow, pow_succ', pow_mul]
      ring
    rw [e3]
    exact Valuation.map_add_lt _ h2 hte

end Nf0DfA
end G
end PadicSections
