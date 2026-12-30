import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.Statements

noncomputable section
namespace ProPGrothendieck
open IntermediateField
section
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
theorem intermediateField_fg_of_finiteDimensional (E : IntermediateField F Ω) [FiniteDimensional F E] : E.FG :=
  fg_of_fg_toSubalgebra _ (Subalgebra.fg_of_fg_toSubmodule (Module.Finite.iff_fg.1 (show Module.Finite F E.toSubalgebra.toSubmodule from ‹_›)))
theorem ringEquiv_fixes_adjoin_of_fixes_generators (σ : Ω ≃+* Ω) (S : Set Ω) (h0 : ∀ c, σ (algebraMap F Ω c) = algebraMap F Ω c) (hS : ∀ x ∈ S, σ x = x) :
    ∀ x ∈ adjoin F S, σ x = x := by
  intro x hx
  induction hx using adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap c => exact h0 c
  | add x y _ _ h1 h2 => rw [map_add, h1, h2]
  | inv x _ h1 => rw [map_inv₀, h1]
  | mul x y _ _ h1 h2 => rw [map_mul, h1, h2]
theorem mem_nhds_one_galois_iff_exists_finset [Algebra.IsAlgebraic F Ω] (U : Set (Ω ≃ₐ[F] Ω)) :
    U ∈ nhds 1 ↔ ∃ S : Finset Ω, ∀ σ : Ω ≃ₐ[F] Ω, (∀ x ∈ S, σ x = x) → σ ∈ U := by
  rw [krullTopology_mem_nhds_one_iff]
  constructor
  · rintro ⟨E, hE, hU⟩
    obtain ⟨S, rfl⟩ := intermediateField_fg_of_finiteDimensional E
    refine ⟨S, fun σ hσ => hU ?_⟩
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    exact ringEquiv_fixes_adjoin_of_fixes_generators σ.toRingEquiv S σ.commutes hσ
  · rintro ⟨S, hS⟩
    refine ⟨adjoin F (S : Set Ω), finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun σ hσ => hS σ fun x hx => ?_⟩
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ
    exact hσ x (subset_adjoin _ _ hx)
theorem isAlgebraic_of_trdeg_eq_one_of_trdeg_ne_zero (h1 : Algebra.trdeg F Ω = 1) (E : IntermediateField F Ω) (hE : Algebra.trdeg F E ≠ 0) :
    Algebra.IsAlgebraic E Ω := by
  rw [← trdeg_eq_zero_iff]
  by_contra h
  have h2 := trdeg_add_eq F E (A := Ω)
  rw [h1] at h2
  have : (1 : Cardinal) + 1 ≤ 1 := by
    calc (1 : Cardinal) + 1 ≤ Algebra.trdeg F E + Algebra.trdeg E Ω :=
          add_le_add (Cardinal.one_le_iff_ne_zero.2 hE) (Cardinal.one_le_iff_ne_zero.2 h)
      _ = 1 := h2
  norm_num at this
theorem Cv_of_le_of_trdeg_eq_one {L M : IntermediateField F Ω} {C : Set (ValuationSubring L)} (hL : Cv L C) (hML : M ≤ L)
    (hM : Algebra.trdeg F M = 1) : Cv M ∅ := by
  obtain ⟨⟨S0, hS0⟩, h1, hb, ha, -⟩ := hL
  have hΩ : Algebra.trdeg F Ω = 1 := by
    rw [← trdeg_add_eq F L (A := Ω), h1, trdeg_eq_zero_iff.2 ha, add_zero]
  have hM0 : Algebra.trdeg F M ≠ 0 := by rw [hM]; exact one_ne_zero
  refine ⟨?_, hM, ?_, isAlgebraic_of_trdeg_eq_one_of_trdeg_ne_zero hΩ M hM0, Set.finite_empty⟩
  · obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.1 hM0).transcendental
    have ht' : ¬ IsAlgebraic F (t : Ω) := fun h => ht (IntermediateField.isAlgebraic_iff.2 h)
    have hE : Algebra.trdeg F (adjoin F {(t : Ω)}) ≠ 0 := trdeg_ne_zero_iff.2
      ⟨⟨⟨t, subset_adjoin _ _ rfl⟩, fun h => ht' (by simpa using IntermediateField.isAlgebraic_iff.1 h)⟩⟩
    have := isAlgebraic_of_trdeg_eq_one_of_trdeg_ne_zero hΩ _ hE
    have hle : adjoin F {(t : Ω)} ≤ M := adjoin_simple_le_iff.2 t.2
    have hf : FiniteDimensional (adjoin F {(t : Ω)}) (adjoin (adjoin F {(t : Ω)}) (S0 : Set Ω)) :=
      finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    have hle2 : extendScalars hle ≤ adjoin (adjoin F {(t : Ω)}) (S0 : Set Ω) := by
      intro x hx
      have h3 : x ∈ adjoin F (S0 : Set Ω) := hS0 ▸ hML hx
      have h4 : adjoin F (S0 : Set Ω) ≤ (adjoin (adjoin F {(t : Ω)}) (S0 : Set Ω)).restrictScalars F :=
        adjoin_le_iff.2 (subset_adjoin _ _)
      exact h4 h3
    have : FiniteDimensional (adjoin F {(t : Ω)}) (extendScalars hle) :=
      Module.Finite.of_injective (inclusion hle2).toLinearMap (inclusion hle2).injective
    obtain ⟨S, hS⟩ := intermediateField_fg_of_finiteDimensional (extendScalars hle)
    have h5 := congrArg (restrictScalars F) hS
    rw [adjoin_adjoin_left, extendScalars_restrictScalars] at h5
    exact h5 ▸ fg_adjoin_of_finite ((Set.finite_singleton _).union S.finite_toSet)
  · rw [eq_bot_iff]
    intro x hx
    have h2 : inclusion hML x ∈ algebraicClosure F L := (map_mem_algebraicClosure_iff (inclusion hML)).2 hx
    rw [hb] at h2
    obtain ⟨c, hc⟩ := mem_bot.1 h2
    exact mem_bot.2 ⟨c, (inclusion hML).injective (((inclusion hML).commutes c).trans hc)⟩
theorem mem_geometricGroup_iff_fixes_isAlgebraic {L : IntermediateField F Ω} (s : Ω ≃ₐ[L] Ω) : s ∈ Ge L ↔ ∀ x, IsAlgebraic F x → s x = x :=
  mem_fixingSubgroup_iff _
theorem exists_geometricGroup_eq_of_fixes {L M : IntermediateField F Ω} (s : Ge L) (hs : ∀ x ∈ M, s.1 x = x) : ∃ t : Ge M, ∀ x, t.1 x = s.1 x :=
  ⟨⟨{ s.1.toRingEquiv with commutes' := fun c => hs c.1 c.2 }, (mem_geometricGroup_iff_fixes_isAlgebraic _).2 ((mem_geometricGroup_iff_fixes_isAlgebraic _).1 s.2)⟩, fun _ => rfl⟩
theorem exists_geometricGroup_eq_of_le {L M : IntermediateField F Ω} (hML : M ≤ L) (s : Ge L) : ∃ t : Ge M, ∀ x, t.1 x = s.1 x :=
  exists_geometricGroup_eq_of_fixes s fun x hx => s.1.commutes ⟨x, hML hx⟩
theorem continuous_geometricGroup_hom_of_compatible {L M : IntermediateField F Ω} (hL : L.FG) [Algebra.IsAlgebraic L Ω] [Algebra.IsAlgebraic M Ω]
    {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (h : Ge L →* Q) (i : Ge M →* Q) (hh : Continuous h)
    (hi : ∀ (s : Ge L) (t : Ge M), (∀ x, t.1 x = s.1 x) → i t = h s) : Continuous i := by
  classical
  obtain ⟨S0, hS0⟩ := hL
  refine continuous_of_continuousAt_one i fun W hW => ?_
  rw [map_one, ← map_one h] at hW
  obtain ⟨U, hU, hUW⟩ := (mem_nhds_subtype _ _ _).1 (hh.continuousAt hW)
  obtain ⟨S, hS⟩ := (mem_nhds_one_galois_iff_exists_finset U).1 hU
  refine (mem_nhds_subtype _ _ _).2 ⟨{σ | ∀ x ∈ S ∪ S0, σ x = x}, (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S ∪ S0, fun _ h => h⟩, fun t ht => ?_⟩
  have h0 : ∀ x ∈ L, t.1 x = x := by
    intro x hx
    rw [← hS0] at hx
    exact ringEquiv_fixes_adjoin_of_fixes_generators t.1.toRingEquiv S0 (fun c => t.1.commutes (algebraMap F M c))
      (fun y hy => ht y (Finset.mem_union_right _ hy)) x hx
  obtain ⟨s, hs⟩ := exists_geometricGroup_eq_of_fixes (L := M) (M := L) t h0
  have h1 : h s ∈ W := hUW (a := s) (hS s.1 fun x hx => (hs x).trans (ht x (Finset.mem_union_left _ hx)))
  show i t ∈ W
  rwa [hi s t fun x => (hs x).symm]
theorem mem_of_mem_of_mem_constantExtension [CharZero F] [IsAlgClosed Ω] {L M : IntermediateField F Ω} (hML : M ≤ L) [Algebra.IsAlgebraic M Ω]
    (hs : ∀ σ : algebraicClosure F Ω ≃ₐ[F] algebraicClosure F Ω, ∃ s : Ω ≃ₐ[L] Ω, ∀ c : algebraicClosure F Ω, s (c : Ω) = (σ c : Ω))
    (x : Ω) (hx : x ∈ L) (hx' : x ∈ CurvesBelowTowersStatements.GeometricFunctionField M) : x ∈ M := by
  have : IsAlgClosure M Ω := ⟨inferInstance, inferInstance⟩
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap F M).injective
  have : IsGalois M Ω := inferInstance
  obtain ⟨y, rfl⟩ : x ∈ Set.range (algebraMap M Ω) := by
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro γ
    obtain ⟨s, hs⟩ := hs (algebraicClosure.algEquivOfAlgEquiv (γ.restrictScalars F))
    have h1 := ringEquiv_fixes_adjoin_of_fixes_generators (F := algebraicClosure F Ω) (γ.toRingEquiv.trans s.symm.toRingEquiv) (M : Set Ω)
      (fun c => by
        show s.symm (γ c) = c
        rw [AlgEquiv.symm_apply_eq, hs]; rfl)
      (fun z hz => by
        show s.symm (γ z) = z
        rw [show γ z = z from γ.commutes ⟨z, hz⟩]; exact s.symm.commutes ⟨z, hML hz⟩) x hx'
    have h2 : s.symm (γ x) = x := h1
    rw [AlgEquiv.symm_apply_eq] at h2
    rw [h2]; exact s.commutes ⟨x, hx⟩
  exact y.2
end
end ProPGrothendieck
