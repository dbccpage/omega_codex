import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.Elimination.Reduction

namespace PadicSections
namespace G
namespace TranscendenceDegreeBound

open MvPolynomial

theorem ncard_cases {r : ℕ} (s : Set (Fin r)) (h : r - 1 ≤ s.ncard) :
    s = Set.univ ∨ ∃ j, s = {j}ᶜ := by
  by_cases hs : s = Set.univ
  · exact Or.inl hs
  · right
    obtain ⟨j, hj⟩ : ∃ j, j ∉ s := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact hs (Set.eq_univ_of_forall hc)
    refine ⟨j, Set.eq_of_subset_of_ncard_le (fun x hx hxj => hj (hxj ▸ hx)) ?_ (Set.toFinite _)⟩
    have h1 : ({j}ᶜ : Set (Fin r)).ncard = r - 1 := by
      rw [Set.ncard_eq_toFinset_card']
      simp only [Set.toFinset_compl, Set.toFinset_singleton]
      rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    rw [h1]
    exact h

theorem aeval_mk {K : Type} [Field K] {r : ℕ} (Q : Ideal (MvPolynomial (Fin r) K))
    (q : MvPolynomial (Fin r) K) :
    aeval (fun i => Ideal.Quotient.mk Q (X i)) q = Ideal.Quotient.mk Q q := by
  have h := MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ K Q)
  have h2 := congrArg (fun φ : MvPolynomial (Fin r) K →ₐ[K] _ => φ q) h
  simpa [Function.comp_def] using h2.symm


theorem core {K : Type} [Field K] {r : ℕ} (Q : Ideal (MvPolynomial (Fin r) K)) (s : Set (Fin r))
    (hind : AlgebraicIndependent K (fun i : s => Ideal.Quotient.mk Q (X (i : Fin r))))
    (q : MvPolynomial (Fin r) K) (hq : q ∈ Q) (hv : (↑q.vars : Set (Fin r)) ⊆ s) : q = 0 := by
  obtain ⟨q', rfl⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range q
    (Subtype.val : s → Fin r) Subtype.val_injective (by simpa using hv)
  have h0 : aeval (fun i : s => Ideal.Quotient.mk Q (X (i : Fin r))) q' = 0 := by
    have := aeval_mk Q (rename (Subtype.val : s → Fin r) q')
    rw [aeval_rename, Ideal.Quotient.eq_zero_iff_mem.mpr hq] at this
    simpa [Function.comp_def] using this
  have hq' : q' = 0 := by
    have hinj := (algebraicIndependent_iff_injective_aeval).mp hind
    exact (injective_iff_map_eq_zero _).mp hinj q' h0
  simp [hq']

theorem main : E1Trdeg := by
  intro k K _ _ _ htr r Q hQ hQk
  let A := MvPolynomial (Fin r) K ⧸ Q
  let y : Fin r → A := fun i => Ideal.Quotient.mk Q (X i)
  have : Q.IsPrime := hQ
  have : IsDomain A := Ideal.Quotient.isDomain Q
  have : FaithfulSMul k K := (faithfulSMul_iff_algebraMap_injective k K).mpr (algebraMap k K).injective
  have : FaithfulSMul K A := (faithfulSMul_iff_algebraMap_injective K A).mpr (algebraMap K A).injective
  have hk : AlgebraicIndependent k y := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    apply hQk p hp0
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← aeval_mk, MvPolynomial.aeval_map_algebraMap]
    exact hp
  have htop : ∀ a : A, a ∈ Algebra.adjoin K (Set.range y) := by
    intro a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← MvPolynomial.aeval_range]
    exact ⟨q, aeval_mk Q q⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range y)) A :=
    ⟨fun a => isAlgebraic_algebraMap (⟨a, htop a⟩ : Algebra.adjoin K (Set.range y))⟩
  obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := K) (Set.range y)
  have htf : t.Finite := (Set.finite_range y).subset hts
  have hadd := trdeg_add_eq k K (A := A)
  have hle := hk.cardinalMk_le_trdeg
  have hcard : Cardinal.mk t = (t.ncard : Cardinal) := by
    have : Finite t := htf
    rw [← Nat.card_coe_set_eq, Nat.cast_card]
  rw [← hadd, htr, ← ht.cardinalMk_eq_trdeg, hcard, Cardinal.mk_fin] at hle
  have hle' : r ≤ 1 + t.ncard := by exact_mod_cast hle
  have hyinj : Function.Injective y := hk.injective
  let s : Set (Fin r) := y ⁻¹' t
  have hsn : s.ncard = t.ncard := Set.ncard_preimage_of_injective_subset_range hyinj hts
  have hind : AlgebraicIndependent K (fun i : s => Ideal.Quotient.mk Q (X (i : Fin r))) :=
    ht.1.comp (fun i : s => (⟨y i, i.2⟩ : t))
      (fun a b h => Subtype.ext (hyinj (congrArg Subtype.val h)))
  rcases ncard_cases s (by omega) with hs | ⟨j, hs⟩
  · left
    rw [Submodule.eq_bot_iff]
    intro q hq
    exact core Q s hind q hq (by rw [hs]; exact Set.subset_univ _)
  · right
    refine ⟨j, fun q hq hj => core Q s hind q hq ?_⟩
    rw [hs]
    intro i hi hij
    subst hij
    exact hj hi

end TranscendenceDegreeBound

theorem e1Trdeg_holds : E1Trdeg := TranscendenceDegreeBound.main

end G
end PadicSections
