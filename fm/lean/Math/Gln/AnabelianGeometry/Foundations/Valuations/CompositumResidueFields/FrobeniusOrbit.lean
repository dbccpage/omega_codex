import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.ResiduePowers
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.Lifting
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.Frobenius

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial

theorem valuation_pow_sub_lt_one_iff_residue_pow_eq {M : Type} [Field M] (v : ValuationSubring M) (x : M) (hx : x ∈ v)
    (n : ℕ) : v.valuation (x ^ n - x) < 1 ↔
      IsLocalRing.residue v ⟨x, hx⟩ ^ n = IsLocalRing.residue v ⟨x, hx⟩ := by
  rw [← sub_eq_zero, ← map_pow, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]
  simp

theorem pow_pow_mul_eq_self_of_pow_pow_eq₅ {L : Type*} [Field L] (p : ℕ) (a : L) (e m : ℕ)
    (h : a ^ (p ^ e) = a) : a ^ (p ^ (e * m)) = a := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem valuation_pow_factorial_card_sub_lt_one {M G : Type} [Field M] [Group G] [Finite G]
    [MulSemiringAction G M] (p : ℕ) (hp : p.Prime) [CharP M p] (v : ValuationSubring M) (e : ℕ)
    (hw : ∀ x ∈ v, (∀ g : G, g • x = x) → v.valuation (x ^ (p ^ e) - x) < 1) :
    ∀ u ∈ v, v.valuation (u ^ (p ^ (e * (Nat.card G).factorial)) - u) < 1 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  intro u hu
  have hK : ∀ x ∈ FixedPoints.subfield G M, x ∈ v → v.valuation (x ^ (p ^ e) - x) < 1 :=
    fun x hx hxv => hw x hxv (fun g => hx g)
  have hdeg : (prodXSubSMul G M u).natDegree ≤ Nat.card G := by
    unfold prodXSubSMul
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_univ]
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_surjective _ QuotientGroup.mk_surjective
  obtain ⟨j, hj1, hjD, hj⟩ := exists_valuation_pow_sub_lt_one_of_root p hp v (FixedPoints.subfield G M) e (Nat.card G)
    hK u hu (prodXSubSMul G M u) (prodXSubSMul.monic G M u).ne_zero hdeg
    (fun i g => prodXSubSMul.coeff G M u g i) (prodXSubSMul.eval G M u)
  rw [valuation_pow_sub_lt_one_iff_residue_pow_eq v u hu] at hj ⊢
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hj1 hjD
  have := pow_pow_mul_eq_self_of_pow_pow_eq₅ p (IsLocalRing.residue v ⟨u, hu⟩) (e * j) c hj
  rw [hc, ← mul_assoc]
  exact this

theorem residueFieldPowFixed_holds : ResidueFieldPowFixed := by
  intro M G _ _ _ _ p hp _ v e N he hN hw hgen u hu
  have hF : Fact p.Prime := ⟨hp⟩
  set m := e * (Nat.card G).factorial
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (Nat.factorial_ne_zero _))
  have horb := valuation_pow_factorial_card_sub_lt_one p hp v e hw
  obtain ⟨b, hb, hub⟩ := liftToConjugateIntersection_proof M G p hp v m hm1 horb u hu
  have hbq := frobeniusIdModMaxOnConjugateInter_proof M G p hp v e N m he hN (Dvd.intro _ rfl) hm1 hw hgen
    horb b hb
  have e1 : u ^ (p ^ (e * N)) - u = (u - b) ^ (p ^ (e * N)) + (b ^ (p ^ (e * N)) - b) - (u - b) := by
    rw [sub_pow_char_pow]; ring
  rw [e1]
  have hq : p ^ (e * N) ≠ 0 := pow_ne_zero _ hp.ne_zero
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ hub)
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hbq)
  rw [map_pow]; exact pow_lt_one₀ zero_le hub hq

end KummerReductionSourceData
end G
end PadicSections
