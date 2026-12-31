import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.CommonResidue
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.Conjugacy

noncomputable section

namespace PadicSections
namespace G
namespace InfinitelyManyPlacesLemmas

open Polynomial

theorem conj {K : Type} [Field K] (s s' : ValuationSubring (HE.Cl K))
    (h : HE.below s = HE.below s') : ∃ g : HE.GK K, HE.act g s = s' := by
  have hc : s.comap (⊥ : IntermediateField K (HE.Cl K)).val.toRingHom =
      s'.comap (⊥ : IntermediateField K (HE.Cl K)).val.toRingHom := by
    ext x
    obtain ⟨k, hk⟩ := IntermediateField.mem_bot.mp x.2
    have := congrArg (fun V => k ∈ V) h
    simp only [HE.below, ValuationSubring.mem_comap] at this
    simp only [ValuationSubring.mem_comap]
    change (x : HE.Cl K) ∈ s ↔ (x : HE.Cl K) ∈ s'
    rw [← hk]
    exact Iff.of_eq this
  obtain ⟨g, -, hg⟩ := valuationSubringsConjugate_holds K ⊥ s s' hc
  exact ⟨g, hg⟩

theorem top_val {L : Type} [Field L] {y : L} (h : (⊤ : ValuationSubring L).valuation y < 1) :
    y = 0 := by
  have h2 := (ValuationSubring.mem_nonunits_iff _).2 h
  rcases (ValuationSubring.mem_nonunits_iff_or _).1 h2 with h0 | h0
  · exact h0
  · exact absurd (ValuationSubring.mem_top _) h0

theorem fr_ne_top (p : ℕ) [Fact p.Prime] (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K']
    [Algebra F K'] (hK : B.IsFunField F K') {g : HE.GK K'} {n : ℕ}
    (hF : HE.Fr p g (⊤ : ValuationSubring (HE.Cl K')) n) : False := by
  obtain ⟨-, ⟨x, hx, -⟩, -⟩ := hK
  have h1 := top_val (hF.2.2 (algebraMap K' (HE.Cl K') x) (ValuationSubring.mem_top _))
  rw [AlgEquiv.commutes, sub_eq_zero, ← map_pow] at h1
  have h2 : x ^ (p ^ n) = x := (algebraMap K' (HE.Cl K')).injective h1.symm
  apply hx
  refine ⟨Polynomial.X ^ (p ^ n) - Polynomial.X, ?_, by simp [h2]⟩
  apply Polynomial.Monic.ne_zero
  apply Polynomial.monic_X_pow_sub
  refine Polynomial.degree_X_le.trans_lt ?_
  exact_mod_cast Nat.one_lt_pow (by have := hF.1; omega) (Fact.out : p.Prime).one_lt

theorem fix_fin {L : Type} [Field L] {q : ℕ} (hq : 2 ≤ q) : {y : L | y ^ q = y}.Finite := by
  classical
  have hne : (X ^ q - X : L[X]) ≠ 0 := by
    apply Polynomial.Monic.ne_zero
    apply Polynomial.monic_X_pow_sub
    refine Polynomial.degree_X_le.trans_lt ?_
    exact_mod_cast (by omega : 1 < q)
  refine ((X ^ q - X : L[X]).roots.toFinset.finite_toSet).subset ?_
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy
  simp [Multiset.mem_toFinset, mem_roots hne, hy]

theorem kSet_infinite (p : ℕ) [Fact p.Prime] : (HE.kSet (K := RatFunc (ZMod p)) p).Infinite := by
  intro hfin
  set m := (HE.kSet (K := RatFunc (ZMod p)) p).ncard
  have hp := (Fact.out : p.Prime)
  have hlt : m < p ^ (m + 1) := by
    calc m < m + 1 := Nat.lt_succ_self m
      _ ≤ 2 ^ (m + 1) := (Nat.lt_two_pow_self).le
      _ ≤ p ^ (m + 1) := Nat.pow_le_pow_left hp.two_le _
  let f := (IsAlgClosed.lift : GaloisField p (m + 1) →ₐ[ZMod p] HE.Cl (RatFunc (ZMod p)))
  have hsub : Set.range f ⊆ HE.kSet (K := RatFunc (ZMod p)) p := by
    rintro _ ⟨x, rfl⟩
    refine ⟨m + 1, by omega, ?_⟩
    rw [← map_pow]
    congr 1
    letI := Fintype.ofFinite (GaloisField p (m + 1))
    have := FiniteField.pow_card x
    rwa [Fintype.card_eq_nat_card, GaloisField.card p (m + 1) (by omega)] at this
  have hcard : (Set.range f).ncard = p ^ (m + 1) := by
    rw [Set.ncard_range_of_injective (show Function.Injective f from f.toRingHom.injective), GaloisField.card p (m + 1) (by omega)]
  have := Set.ncard_le_ncard hsub hfin
  omega

end InfinitelyManyPlacesLemmas
end G
end PadicSections
