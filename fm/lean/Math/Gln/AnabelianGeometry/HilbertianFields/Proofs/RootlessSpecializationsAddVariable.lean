import Gln.AnabelianGeometry.HilbertianFields.SpecializationStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open Polynomial Filter

theorem ext (hD : HilbertianFields.MonicRootDegreeBound) : HilbertianFields.RootlessSpecializationsAddVariable := by
  intro K R _ _ _ _ _ U G H g g0 hH
  classical
  have hm : ∀ (φ : R →ₐ[K] K) (p : R[X]), (mapAlgHom φ).toRingHom p = p.map φ.toRingHom := fun φ p => congrFun (coe_mapAlgHom φ) p
  have nz : ∀ p : R[X], p ≠ 0 → ∀ᶠ φ : R →ₐ[K] K in U, (mapAlgHom φ).toRingHom p ≠ 0 := fun p p0 =>
    (G.1 _ (leadingCoeff_ne_zero.2 p0)).mono fun φ h e => h (by
      have := congrArg (fun q => q.coeff p.natDegree) e
      simp only [hm, coeff_map, coeff_zero] at this
      exact this)
  have one : ∀ h ∈ H, ∀ᶠ φ : R →ₐ[K] K in U, ∀ x, ¬ (h.map (mapAlgHom φ).toRingHom).IsRoot x := by
    intro h hh
    obtain ⟨mo, ⟨a, b, d, d0, e⟩, nr⟩ := hH h hh
    by_contra hn
    have ex := Ultrafilter.eventually_not.2 hn
    obtain ⟨ξ, hξ⟩ : ∃ ξ : (R →ₐ[K] K) → K[X], ∀ᶠ φ : R →ₐ[K] K in U, (h.map (mapAlgHom φ).toRingHom).IsRoot (ξ φ) :=
      Eventually.choice (ex.mono fun φ h => by simpa only [not_forall, not_not] using h)
    obtain ⟨D, hDg⟩ : ∃ D, ∀ i, (h.coeff i).natDegree ≤ D := ⟨h.support.sup fun i => (h.coeff i).natDegree, fun i => by
      by_cases c : h.coeff i = 0
      · simp [c]
      · exact Finset.le_sup (f := fun i => (h.coeff i).natDegree) (mem_support_iff.2 c)⟩
    have fin : {c : K | d.eval (algebraMap K R c) = 0}.Finite :=
      (d.roots.toFinset.finite_toSet.preimage (algebraMap K R).injective.injOn).subset fun c hc => by
        simpa [d0] using hc
    obtain ⟨s, hs, sc⟩ := fin.infinite_compl.exists_subset_card_eq (D + 1)
    have val : ∀ c ∈ s, ∃ r : R, ∀ᶠ φ : R →ₐ[K] K in U, φ r = (ξ φ).eval c := fun c hc => by
      refine G.2 (h.map (evalRingHom (algebraMap K R c))) _ (mo.map _)
        ⟨a.map (evalRingHom (algebraMap K R c)), b.map (evalRingHom (algebraMap K R c)), d.eval (algebraMap K R c), hs hc, ?_⟩
        (hξ.mono fun φ hφ => ?_)
      · rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, e, map_C]
        rfl
      · have h1 := hφ.map (f := evalRingHom c)
        have h2 : (evalRingHom c).comp (mapAlgHom φ).toRingHom = φ.toRingHom.comp (evalRingHom (algebraMap K R c)) := by
          refine Polynomial.ringHom_ext (fun x => ?_) ?_
          · rw [RingHom.comp_apply, hm]
            simp
          · rw [RingHom.comp_apply, hm]
            simp
        rw [Polynomial.map_map, h2, ← Polynomial.map_map] at h1
        exact h1
    choose! r hr using val
    obtain ⟨φ, ⟨h1, h2⟩, h3⟩ := ((hξ.and ((eventually_all_finset s).2 hr)).and
      (nz _ (nr (∑ c ∈ s, C (r c) * (Lagrange.basis s id c).map (algebraMap K R))))).exists
    have dg : (ξ φ).natDegree ≤ D := hD K _ _ D (mo.map _) (fun i => by
      rw [coeff_map, hm]
      exact natDegree_map_le.trans (hDg i)) h1
    have e1 : (mapAlgHom φ).toRingHom (∑ c ∈ s, C (r c) * (Lagrange.basis s id c).map (algebraMap K R)) = ξ φ := by
      rw [Lagrange.eq_interpolate (f := ξ φ) (s := s) (v := id) (Set.injOn_id _)
        (degree_le_natDegree.trans_lt (by rw [sc]; exact_mod_cast Nat.lt_succ_of_le dg)), Lagrange.interpolate_apply, map_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      have : φ.toRingHom.comp (algebraMap K R) = RingHom.id K := RingHom.ext fun x => φ.commutes x
      rw [hm, Polynomial.map_mul, map_C, Polynomial.map_map, this, Polynomial.map_id, id, ← h2 c hc]
      rfl
    apply h3
    rw [← eval₂_at_apply, e1, ← eval_map]
    exact h1
  obtain ⟨φ, h1, h2⟩ := ((nz g g0).and ((eventually_all_finset H).2 one)).exists
  exact ⟨mapAlgHom φ, h1, h2⟩
end HilbertianFields.HilbertianProofs
