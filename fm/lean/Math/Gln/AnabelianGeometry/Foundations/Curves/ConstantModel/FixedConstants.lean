import Mathlib

noncomputable section

open Classical

namespace PadicSections.G.TranscendentalAutomorphismFix

theorem trans_of_not_mem {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] (x : Ω)
    (hx : ∀ c, algebraMap k Ω c ≠ x) : Transcendental k x := by
  intro halg
  have hint : IsIntegral k x := halg.isIntegral
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one k x h1
  exact hx c hc

theorem aut_fix {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed k] [IsAlgClosed Ω]
    (htr : Cardinal.aleph0 ≤ Algebra.trdeg k Ω) (x : Ω) (hfix : ∀ σ : Ω ≃ₐ[k] Ω, σ x = x) :
    ∃ c, algebraMap k Ω c = x := by
  by_contra hne
  push_neg at hne
  have htx := trans_of_not_mem x hne
  have hind : AlgebraicIndepOn k id ({x} : Set Ω) := by
    show AlgebraicIndependent k (fun i : ({x} : Set Ω) => id (i : Ω))
    exact (algebraicIndependent_unique_type_iff).2 htx
  obtain ⟨t, hxt, ht⟩ := exists_isTranscendenceBasis_superset hind
  have hinf : ∃ y ∈ t, y ≠ x := by
    by_contra h
    push_neg at h
    have hsub : t ⊆ {x} := fun y hy => h y hy
    have hfin : Cardinal.mk t < Cardinal.aleph0 :=
      Cardinal.lt_aleph0_iff_set_finite.2 ((Set.finite_singleton x).subset hsub)
    rw [ht.cardinalMk_eq_trdeg] at hfin
    exact absurd htr (not_le.2 hfin)
  obtain ⟨y, hyt, hyx⟩ := hinf
  let v : t → Ω := Subtype.val
  let e : t ≃ t := Equiv.swap ⟨x, hxt rfl⟩ ⟨y, hyt⟩
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis v ht
  let E : Algebra.adjoin k (Set.range v) ≃ₐ[k] Algebra.adjoin k (Set.range v) :=
    ht.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv k e).trans ht.1.aevalEquiv)
  let σr : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω (E : Algebra.adjoin k (Set.range v) ≃+* Algebra.adjoin k (Set.range v))
  have hσ : ∀ s, σr (algebraMap _ Ω s) = algebraMap _ Ω (E s) := fun s =>
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω (E : Algebra.adjoin k (Set.range v) ≃+* Algebra.adjoin k (Set.range v)) s
  have hv : ∀ i : t, σr (v i) = v (e i) := by
    intro i
    have h1 : v i = algebraMap _ Ω (ht.1.aevalEquiv (MvPolynomial.X i)) := by
      rw [AlgebraicIndependent.algebraMap_aevalEquiv, MvPolynomial.aeval_X]
    have h2 : v (e i) = algebraMap _ Ω (ht.1.aevalEquiv (MvPolynomial.X (e i))) := by
      rw [AlgebraicIndependent.algebraMap_aevalEquiv, MvPolynomial.aeval_X]
    rw [h1, h2, hσ]
    congr 1
    simp [E]
  let σ : Ω ≃ₐ[k] Ω :=
    { σr with
      commutes' := fun r => by
        have h := hσ (algebraMap k _ r)
        rw [AlgEquiv.commutes] at h
        have e1 : algebraMap (Algebra.adjoin k (Set.range v)) Ω (algebraMap k _ r) = algebraMap k Ω r := rfl
        rw [e1] at h
        exact h }
  have hx' : σ x = y := by
    have h := hv ⟨x, hxt rfl⟩
    simp only [v, e, Equiv.swap_apply_left] at h
    exact h
  exact hyx (hx'.symm.trans (hfix σ))

end PadicSections.G.TranscendentalAutomorphismFix
