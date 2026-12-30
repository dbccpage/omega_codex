import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem fixed_of_fixes_inter {L A : Type} [Field L] [Field A] [Algebra L A] [IsAlgClosed A]
    [Algebra.IsAlgebraic L A] (T E : IntermediateField L A) (e : A) (he : e ∈ E)
    (hfixed : ∀ ρ : A ≃ₐ[L] A, (∀ t ∈ T, ρ t = t) → ρ e = e)
    (σ0 : A ≃ₐ[L] A) (hσ0 : ∀ c ∈ T, c ∈ E → σ0 c = c) : σ0 e = e := by
  haveI : Algebra.IsAlgebraic T A := inferInstance
  haveI : IsAlgClosure T A := ⟨‹_›, inferInstance⟩
  haveI : Normal T A := IsAlgClosure.normal T A
  have hint : IsIntegral T e := Algebra.IsIntegral.isIntegral e
  set q : A[X] := (minpoly T e).map (algebraMap T A) with hqdef
  have hqm : q.Monic := (minpoly.monic hint).map _
  have hroots : ∀ r ∈ q.roots, r = e := by
    intro r hr
    rw [mem_roots hqm.ne_zero, IsRoot, hqdef, eval_map] at hr
    have hr0 : aeval r (minpoly T e) = 0 := by rw [aeval_def]; exact hr
    obtain ⟨ρT, hρ⟩ := minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic e) hr0
    have h2 := hfixed (ρT.restrictScalars L) (fun t ht => ρT.commutes ⟨t, ht⟩)
    exact ρT.injective (hρ.trans h2.symm)
  have hq : q = (X - C e) ^ q.natDegree := by
    have h1 := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hqm
      IsAlgClosed.card_roots_eq_natDegree
    rw [Multiset.eq_replicate_card.2 hroots, Multiset.map_replicate, Multiset.prod_replicate,
      IsAlgClosed.card_roots_eq_natDegree] at h1
    exact h1.symm
  have hn : 0 < q.natDegree := by
    rw [hqdef, natDegree_map]; exact minpoly.natDegree_pos hint
  have hT : ∀ i, q.coeff i ∈ T := fun i => by
    rw [hqdef, coeff_map]; exact ((minpoly T e).coeff i).2
  have hE : ∀ i, q.coeff i ∈ E := by
    intro i
    have : (X - C e) ^ q.natDegree = ((X - C (⟨e, he⟩ : E)) ^ q.natDegree).map E.val := by
      simp [Polynomial.map_pow]
    rw [hq, this, coeff_map]
    exact SetLike.coe_mem _
  have hmap : q.map (σ0 : A →+* A) = q := Polynomial.ext fun i => by
    rw [coeff_map]; exact hσ0 _ (hT i) (hE i)
  rw [hq] at hmap
  have h3 := congrArg (eval e) hmap
  simp [Polynomial.map_pow] at h3
  rw [zero_pow hn.ne'] at h3
  have h4 := pow_eq_zero_iff hn.ne' |>.1 h3
  exact (sub_eq_zero.1 h4).symm

end G
end PadicSections
