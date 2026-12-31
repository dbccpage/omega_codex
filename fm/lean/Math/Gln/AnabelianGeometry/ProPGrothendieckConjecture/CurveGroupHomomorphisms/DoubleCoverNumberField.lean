import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.LocalExample
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.NonabelianProPQuotient

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
theorem not_commute_of_sf {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {a b : Fin 2 → Q} (h : IsProPSurfaceGroup p a b) :
    a 0 * a 1 ≠ a 1 * a 0 := fun e => by
  have := grp_heis_finite p
  let u : grp_Heis p := ⟨1, 0, 0⟩
  let v : grp_Heis p := ⟨0, 1, 0⟩
  obtain ⟨t, ⟨-, ht, -⟩, -⟩ := h.2.2 _ (grp_heis_pgroup p) ![u, v] (fun _ => 1) (by simp [rel, List.ofFn_succ])
  have e1 := congrArg t e
  rw [map_mul, map_mul, show t (a 0) = u from congrFun ht 0, show t (a 1) = v from congrFun ht 1] at e1
  have e3 := congrArg grp_Heis.c e1
  simp [u, v, grp_heis_mul] at e3

theorem sp_of_numberField (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K] [FiniteDimensional ℚ K] : IsSubPadic p K := by
  let f : K →ₐ[ℚ] Qb p := IsAlgClosed.lift
  have := finiteDimensional_adjoin_range_algHom (B := ℚ_[p]) f
  exact ⟨adjoin ℚ_[p] (Set.range f), _, _, intermediateField_fg_of_finiteDimensional _, ⟨f.toRingHom.codRestrict _ fun x => subset_adjoin _ _ ⟨x, rfl⟩⟩⟩

theorem exists_continuous_galois_inclusion_isOpen_range {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {M L : IntermediateField K Ω} (hML : M ≤ L) (hL : L.FG)
    [Algebra.IsAlgebraic L Ω] [Algebra.IsAlgebraic M Ω] : ∃ r : (Ω ≃ₐ[L] Ω) →* (Ω ≃ₐ[M] Ω),
      Continuous r ∧ IsOpen (r.range : Set (Ω ≃ₐ[M] Ω)) ∧ ∀ s x, r s x = s x := by
  let r : (Ω ≃ₐ[L] Ω) →* (Ω ≃ₐ[M] Ω) :=
    MonoidHom.mk' (fun s => { s.toRingEquiv with commutes' := fun c => s.commutes ⟨c.1, hML c.2⟩ }) fun _ _ => rfl
  refine ⟨r, continuous_of_continuousAt_one r fun W hW => ?_, Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_, fun _ _ => rfl⟩
  · rw [map_one] at hW
    obtain ⟨S, hS⟩ := (mem_nhds_one_galois_iff_exists_finset W).1 hW
    exact (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S, fun σ h => hS (r σ) h⟩
  · obtain ⟨S, hS⟩ := hL
    refine (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S, fun σ h => ⟨{ σ.toRingEquiv with commutes' := fun c => ?_ }, rfl⟩⟩
    exact ringEquiv_fixes_adjoin_of_fixes_generators σ.toRingEquiv S (fun c => σ.commutes (algebraMap K M c)) h c.1 (hS.ge c.2)

theorem doubleCoverNumberFieldExample_of (hn : CurveWithDoubleCoverExists) : DoubleCoverNumberFieldExample := by
  intro p _ h2
  obtain ⟨K, Ω, _, iK, hK, _, _, _, _, _, M, L, hML, hM, hL, hG, hr⟩ := hn ℚ 2
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  obtain rfl : iK = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  have : Algebra.IsAlgebraic ℚ (algebraicClosure K Ω) := Algebra.IsAlgebraic.trans ℚ K _
  obtain ⟨Q, _, _, _, _, a, b, h, hS, hQ, ⟨-, -, i, hi, hc⟩, -⟩ := im_core inF pk geometricGroup_comparison prp_holds p h2 le_rfl
    ⟨(IsAlgClosed.lift : algebraicClosure K Ω →ₐ[ℚ] Qb p).toRingHom⟩ hML hM hL hG hr
  have := hM.2.2.2.1
  have := hL.2.2.2.1
  obtain ⟨r, r1, r2, r3⟩ := exists_continuous_galois_inclusion_isOpen_range hML hL.1
  have hcl := isClosed_map_maxProPUnramifiedKernel M (isClosed_Ge M) ∅ p
  have hno := normal_map_Nu M ∅ p
  have hmem : ∀ t : Ge M, t.1 ∈ (MaxProPUnramifiedKernel M ∅ p).map (Ge M).subtype ↔ i t = 1 := fun t =>
    (Subgroup.mem_map_iff_mem (f := (Ge M).subtype) Subtype.val_injective).trans (hi ▸ Iff.rfl)
  have hle : (MaxProPUnramifiedKernel M ∅ p).map (Ge M).subtype ≤ Ge M := Subgroup.map_subtype_le _
  generalize hN : (MaxProPUnramifiedKernel M ∅ p).map (Ge M).subtype = N at hcl hno hmem hle
  refine ⟨K, Ω, (Ω ≃ₐ[M] Ω) ⧸ N, _, ‹_›, _, _, ‹_›, L, M, ∅, ∅, _, _, inferInstance, inferInstance,
    (QuotientGroup.mk' N).comp r, QuotientGroup.mk' N, ?_, sp_of_numberField p K, hL, hM, QuotientGroup.continuous_mk,
    QuotientGroup.mk'_surjective N, (QuotientGroup.ker_mk' N).trans hN.symm, ?_, QuotientGroup.continuous_mk.comp r1, ?_,
    fun s hs => ?_, fun s t e x hx => ?_⟩
  · rintro rfl
    rw [relfinrank_self] at hr
    norm_num at hr
  · obtain ⟨s, hs⟩ := hQ.2.1 (a 0)
    obtain ⟨s', hs'⟩ := hQ.2.1 (a 1)
    obtain ⟨t, ht⟩ := exists_geometricGroup_eq_of_le hML s
    obtain ⟨t', ht'⟩ := exists_geometricGroup_eq_of_le hML s'
    refine ⟨t.1, t.2, t'.1, t'.2, fun e => not_commute_of_sf hS ?_⟩
    have e1 := (hmem ((t * t')⁻¹ * (t' * t))).1 (QuotientGroup.eq.1 e)
    rwa [map_mul, map_inv, map_mul, map_mul, hc s t ht, hc s' t' ht', hs, hs', inv_mul_eq_one] at e1
  · rw [MonoidHom.range_comp]
    exact QuotientGroup.isOpenMap_coe _ r2
  · obtain ⟨t, ht⟩ := exists_geometricGroup_eq_of_le hML s
    have e : r s.1 = t.1 := AlgEquiv.ext fun x => (r3 _ x).trans (ht x).symm
    refine (QuotientGroup.eq_one_iff _).2 ?_
    rw [e]
    exact (hmem t).2 ((hc s t ht).trans (hQ.2.2.1 hs))
  · have e1 := (mem_Ge_iff_fixes_algebraic M _).1 (hle (QuotientGroup.eq.1 e)) x hx
    rw [← r3]
    exact ((r s).symm_apply_eq.1 e1).symm
end ProPGrothendieck
