import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.FiniteFieldAutomorphism
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.Generation
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.PeriodicityStatements

noncomputable section

namespace PadicSections
namespace G

open HE

theorem constantPreservingAut_pow_apply {k F : Type} [Field k] [Field F] [Algebra k F] (s : B.ConstantPreservingAut₃ k F)
    (n : ℕ) (x : F) : (PadicSections.O.ConstantPreservingAutPowers.pow s n).σ x = (⇑s.σ)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [PadicSections.O.ConstantPreservingAutPowers.pow_succ_apply, ih, Function.iterate_succ_apply']

theorem iterate_eq_pow_pow_of_map_eq_pow {F : Type} [Field F] (f : F ≃+* F) (y : F) (k : ℕ) (h : f y = y ^ k)
    (N : ℕ) : (⇑f)^[N] y = y ^ (k ^ N) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Function.iterate_succ_apply', ih, map_pow, h, ← pow_mul, pow_succ']

theorem pow_pow_eq_self_of_pow_eq_self₅ {F : Type} [Monoid F] (y : F) (k : ℕ) (h : y ^ k = y) (j : ℕ) :
    y ^ (k ^ j) = y := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, ih, h]

theorem pow_agrees_with_frobenius_pow_on_finsets (hPer : ∀ (K : Type) [Field K] (L : Subfield (Cl K)),
      (∀ a : K, algebraMap K (Cl K) a ∈ L) → ∀ g : L ≃+* L,
      (∀ z : L, (z : Cl K) ∈ Set.range (algebraMap K (Cl K)) → g z = z) →
      ∀ T : Set L, T.Finite → ∃ P : ℕ, 1 ≤ P ∧ ∀ t ∈ T, (⇑g)^[P] t = t) (p : ℕ) (hp : p.Prime) (ka K : Type) [Field ka]
    [Finite ka] [CharP ka p] [Field K] [Algebra ka K] (hF : B.IsFunField ka K)
    (L : Subfield (Cl K)) (hL : ClosureConstantField (K := K) p ≤ L)
    (hK : ∀ a : K, algebraMap K (Cl K) a ∈ L)
    (hT : ∃ T : Set (Cl K), T.Finite ∧
      L = Subfield.closure (Set.range (algebraMap K (Cl K)) ∪ (ClosureConstantField (K := K) p : Set (Cl K)) ∪ T)) :
    letI := SubfieldInclusionAlgebra hL
    ∀ σ s : B.ConstantPreservingAut₃ (ClosureConstantField (K := K) p) L,
      (∀ z : L, (z : Cl K) ∈ Set.range (algebraMap K (Cl K)) → σ.σ z = z) →
      (∀ z : L, (z : Cl K) ∈ Set.range (algebraMap K (Cl K)) → s.σ z = z) →
      ∀ q : ℕ, (∃ d : ℕ, 1 ≤ d ∧ q = p ^ d) →
      (∀ c : ClosureConstantField (K := K) p, s.σ (algebraMap _ L c) = algebraMap _ L c ^ q) →
      ∃ M : ℕ, 1 ≤ M ∧ ∀ S : Set L, S.Finite → ∃ n : ℕ, ∀ x ∈ S,
        (PadicSections.O.ConstantPreservingAutPowers.pow σ M).σ x = (PadicSections.O.ConstantPreservingAutPowers.pow s n).σ x := by
  classical
  letI := SubfieldInclusionAlgebra hL
  intro σ s hσ hs q ⟨d, hd, hq⟩ hsc
  obtain ⟨T, hTf, hgen⟩ := autDeterminedByConstantLevel_holds p hp ka K hF L hL hK hT
  obtain ⟨P1, hP1, hP1T⟩ := hPer K L hK σ.σ hσ T hTf
  obtain ⟨P2, hP2, hP2T⟩ := hPer K L hK s.σ hs T hTf
  have : CharP (Cl K) p := charP_closure_of_charP_base (K := K) p ka
  have hchL : CharP L p := (L.subtype.charP_iff_charP p).2 inferInstance
  refine ⟨d * P1 * P2, Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)), fun S hS => ?_⟩
  choose! mx hmx1 hmx using hgen
  have hm1 : 1 ≤ ∏ x ∈ hS.toFinset, mx x := Nat.one_le_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun x _ => by have := hmx1 x; omega)
  have hdvd : ∀ x ∈ S, mx x ∣ ∏ x ∈ hS.toFinset, mx x := fun x hx =>
    Finset.dvd_prod_of_mem _ (hS.mem_toFinset.mpr hx)
  obtain ⟨a, ha⟩ := autActsAsFrobeniusPowerOnRoots_holds p L hp hchL σ.σ _ hm1
  refine ⟨a * P1 * P2, fun x hx => ?_⟩
  apply hmx x (PadicSections.O.ConstantPreservingAutPowers.pow σ (d * P1 * P2)).σ (PadicSections.O.ConstantPreservingAutPowers.pow s (a * P1 * P2)).σ
  · intro z hz
    exact PadicSections.O.ConstantPreservingAutPowers.pow_fix σ z (hσ z hz) _
  · intro z hz
    exact PadicSections.O.ConstantPreservingAutPowers.pow_fix s z (hs z hz) _
  · intro y hy
    have hym : y ^ (p ^ (∏ x ∈ hS.toFinset, mx x)) = y := by
      obtain ⟨j, hj⟩ := hdvd x hx
      rw [hj, pow_mul]
      exact pow_pow_eq_self_of_pow_eq_self₅ y _ hy j
    have hyc : (y : Cl K) ^ (p ^ (∏ x ∈ hS.toFinset, mx x)) = y := by
      have := congrArg (fun z : L => (z : Cl K)) hym
      simpa using this
    have hyKb : (y : Cl K) ∈ ClosureConstantField (K := K) p :=
      Subfield.subset_closure ⟨_, hm1, hyc⟩
    have hy_eq : algebraMap (ClosureConstantField (K := K) p) L ⟨y, hyKb⟩ = y := Subtype.ext rfl
    have hsy : s.σ y = y ^ q := by
      rw [← hy_eq]
      exact hsc _
    rw [constantPreservingAut_pow_apply, constantPreservingAut_pow_apply, iterate_eq_pow_pow_of_map_eq_pow _ y _ (ha y hym),
      iterate_eq_pow_pow_of_map_eq_pow _ y _ hsy, hq, ← pow_mul, ← pow_mul]
    congr 2
    ring
  · intro t ht
    rw [constantPreservingAut_pow_apply, constantPreservingAut_pow_apply]
    have e1 : (⇑σ.σ)^[d * P1 * P2] t = t := by
      have h : Function.IsPeriodicPt (⇑σ.σ) P1 t := hP1T t ht
      have := h.mul_const (d * P2)
      rw [show d * P1 * P2 = P1 * (d * P2) by ring]
      exact this
    have e2 : (⇑s.σ)^[a * P1 * P2] t = t := by
      have h : Function.IsPeriodicPt (⇑s.σ) P2 t := hP2T t ht
      have := h.const_mul (a * P1)
      exact this
    rw [e1, e2]

end G
end PadicSections

end
