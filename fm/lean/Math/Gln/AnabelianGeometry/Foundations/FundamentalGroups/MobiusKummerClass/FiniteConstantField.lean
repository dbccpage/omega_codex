import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace FiniteFieldOfConstants

private theorem powIter {R : Type} [Monoid R] (p n : ℕ) (x : R) (hx : x ^ (p ^ n) = x) :
    ∀ k : ℕ, x ^ (p ^ (n * k)) = x := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

end FiniteFieldOfConstants

open FiniteFieldOfConstants in
theorem constantsInFiniteField_holds : ConstantsInFiniteField := by
  intro p _ s hs
  classical
  have hp : p.Prime := Fact.out
  haveI : CharP (HE.Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (HE.Cl (RatFunc (ZMod p)))).injective p
  choose n hn1 hnx using hs
  set m : ℕ := p * ∏ x ∈ s.attach, n x.1 x.2 with hm
  have hmp : p ≤ m := by
    have : 1 ≤ ∏ x ∈ s.attach, n x.1 x.2 := Finset.one_le_prod' (fun x _ => hn1 x.1 x.2)
    calc p = p * 1 := (mul_one p).symm
      _ ≤ m := Nat.mul_le_mul_left p this
  have hm1 : 1 ≤ m := le_trans hp.one_lt.le hmp
  let F₁ : Subfield (HE.Cl (RatFunc (ZMod p))) := (iterateFrobenius (HE.Cl (RatFunc (ZMod p))) p m).eqLocusField (RingHom.id _)
  have hmem : ∀ y : HE.Cl (RatFunc (ZMod p)), y ∈ F₁ ↔ y ^ (p ^ m) = y := by
    intro y
    show (iterateFrobenius (HE.Cl (RatFunc (ZMod p))) p m) y = RingHom.id _ y ↔ _
    rw [iterateFrobenius_def]
    rfl
  have hq : 1 < p ^ m := Nat.one_lt_pow (by omega) hp.one_lt
  set P : Polynomial (HE.Cl (RatFunc (ZMod p))) := Polynomial.X ^ (p ^ m) - Polynomial.X
  have hP0 : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero (HE.Cl (RatFunc (ZMod p))) hq
  have hset : (F₁ : Set (HE.Cl (RatFunc (ZMod p)))) = {y | Polynomial.IsRoot P y} := by
    ext y
    simp [P, hmem, sub_eq_zero]
  have hfinset : (F₁ : Set (HE.Cl (RatFunc (ZMod p)))).Finite := by
    rw [hset]; exact Polynomial.finite_setOfPred_isRoot hP0
  haveI hfin : Finite F₁ := hfinset.to_subtype
  refine ⟨F₁, hfin, fun x hx => ⟨m, hm1, (hmem x).1 hx⟩, fun x hx => ?_, ?_⟩
  · rw [hmem]
    have h := powIter p (n x hx) x (hnx x hx) (p * ∏ y ∈ s.attach.erase ⟨x, hx⟩, n y.1 y.2)
    rw [← h]
    congr 2
    rw [hm, ← Finset.mul_prod_erase s.attach (fun y => n y.1 y.2) (Finset.mem_attach _ ⟨x, hx⟩)]
    ring
  · haveI : Fintype F₁ := Fintype.ofFinite F₁
    have hsep : P.Separable := galois_poly_separable p (p ^ m) (dvd_pow_self p (by omega))
    have hroot : (F₁ : Set (HE.Cl (RatFunc (ZMod p)))) = P.rootSet (HE.Cl (RatFunc (ZMod p))) := by
      ext y
      simp [Polynomial.mem_rootSet, hP0, P, hmem, sub_eq_zero]
    have hcard : Nat.card F₁ = p ^ m := by
      have h1 := Polynomial.card_rootSet_eq_natDegree (K := HE.Cl (RatFunc (ZMod p))) hsep
        (IsAlgClosed.splits _)
      rw [FiniteField.X_pow_card_sub_X_natDegree_eq _ hq] at h1
      rw [← h1, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (CompatibilityTheory.Equiv.setCongr hroot)
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := F₁ˣ)
    have hord : orderOf g = p ^ m - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, hcard]
    refine ⟨((g : F₁) : HE.Cl (RatFunc (ZMod p))), (g : F₁).2, fun i hi hip h => ?_⟩
    have h1 : (g : F₁) ^ (p ^ i) = (g : F₁) := Subtype.ext (by simpa using h)
    have h2 : g ^ (p ^ i) = g := Units.ext (by simpa using h1)
    have hpi : 1 < p ^ i := Nat.one_lt_pow (by omega) hp.one_lt
    have h3 : g ^ (p ^ i - 1) = 1 := by
      have : g ^ (p ^ i - 1) * g = 1 * g := by
        rw [← pow_succ, Nat.sub_add_cancel hpi.le, h2, one_mul]
      exact mul_right_cancel this
    have h4 := orderOf_dvd_of_pow_eq_one h3
    rw [hord] at h4
    have h5 := Nat.le_of_dvd (by omega) h4
    have h6 : p ^ m ≤ p ^ i := by omega
    have h7 := (Nat.pow_le_pow_iff_right hp.one_lt).mp h6
    omega

end G
end PadicSections
