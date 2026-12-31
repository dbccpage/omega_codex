import Mathlib
noncomputable section
open Filter Topology MeasureTheory Submodule
open scoped Pointwise
set_option linter.unusedSectionVars false
namespace ArtinSoluble.X.A12.DefiniteUnitaryTraceFormula
variable {G A : Type} [Group G] [AddCommGroup A] [Module ℂ A] (ρ : Representation ℂ G A) (K : Subgroup G)

theorem complemented (c : InnerProductSpace.Core ℂ A) (un : ∀ g a b, c.inner (ρ g a) (ρ g b) = c.inner a b)
    (fin : ∀ a, FiniteDimensional ℂ (span ℂ (.range fun u : K => ρ u a)))
    (adm : ∀ a, ∃ B : Submodule ℂ A, FiniteDimensional ℂ B ∧ ∀ L : A →ₗ[ℂ] A, (∀ (u : K) b, L (ρ u b) = ρ u (L b)) → L a ∈ B) :
    ComplementedLattice (Subrepresentation ρ) := by
  let _ := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ A := .ofCore c.toCore
  have orth (Y : Submodule ℂ A) (g) (h : ∀ y ∈ Y, ρ g⁻¹ y ∈ Y) (a) (m : a ∈ Yᗮ) : ρ g a ∈ Yᗮ := fun y k =>
    (un g⁻¹ _ _).symm.trans (by rw [ρ.inv_self_apply]; exact m _ (h y k))
  refine ⟨fun Y => ⟨⟨Y.1ᗮ, fun g => orth _ g (Y.2 g⁻¹)⟩, .of_eq (Subrepresentation.toSubmodule_injective Y.1.inf_orthogonal_eq_bot)
    (Subrepresentation.toSubmodule_injective (eq_top_iff'.2 fun a => ?_))⟩⟩
  obtain ⟨B, _, hB⟩ := adm a
  have := FiniteDimensional.complete ℂ ↥(B ⊓ Y.1)
  obtain ⟨q, hq, o⟩ := HasOrthogonalProjection.exists_orthogonal (K := B ⊓ Y.1) a
  refine mem_sup.2 ⟨q, hq.2, a - q, fun y hy => ?_, by simp⟩
  let S (a) := span ℂ (.range fun u : K => ρ u a)
  have self (a) : a ∈ S a := subset_span ⟨1, by simp⟩
  have st (a) (u : K) : (S a).map (ρ u) ≤ S a := (map_span_le ..).2 (Set.forall_mem_range.2 fun v => subset_span ⟨u * v, by simp⟩)
  have le (a) (m : a ∈ Y.1) : S a ≤ Y.1 := span_le.2 (Set.range_subset_iff.2 fun u => Y.2 u m)
  obtain ⟨Z, _, qZ, yZ, ZY, sZ⟩ : ∃ Z : Submodule ℂ A, FiniteDimensional ℂ Z ∧ q ∈ Z ∧ y ∈ Z ∧ Z ≤ Y.1 ∧ ∀ u : K, Z ≤ Z.comap (ρ u) :=
    ⟨S q ⊔ S y, inferInstance, mem_sup_left (self q), mem_sup_right (self y), sup_le (le q hq.2) (le y hy),
      fun u => by rw [← Submodule.map_le_iff_le_comap, Submodule.map_sup]; exact sup_le_sup (st q u) (st y u)⟩
  have := FiniteDimensional.complete ℂ Z
  have m := Z.starProjection_apply_mem
  have o' := Z.sub_starProjection_mem_orthogonal
  have b := hB Z.starProjection.1 fun u b => eq_starProjection_of_mem_orthogonal (K := Z) (sZ u (m b)) (by rw [← map_sub]; exact orth Z u (sZ u⁻¹) _ (o' b))
  have e : q - Z.starProjection a = 0 := (inner_self_eq_zero (𝕜 := ℂ)).1 <| by
    nth_rw 2 [← sub_sub_sub_cancel_left _ _ a]
    rw [inner_sub_right, o (q - Z.starProjection a) (sub_mem hq ⟨b, ZY (m a)⟩), o' a _ (sub_mem qZ (m a)), sub_zero]
  rw [sub_eq_zero.1 e]; exact o' a y yZ

theorem atom_induction [ComplementedLattice (Subrepresentation ρ)] (M : Submodule ℂ A) (h : ∀ Y : Subrepresentation ρ, IsAtom Y → Y.1 ≤ M) (a) : a ∈ M := by
  have := (ρ.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule).1 ‹_›
  have m := eq_top_iff'.1 (IsSemisimpleModule.sSup_simples_eq_top (MonoidAlgebra ℂ G) ρ.asModule) a
  rw [sSup_eq_iSup'] at m
  exact iSup_induction _ (motive := fun a : ρ.asModule => ρ.asModuleEquiv a ∈ M) m (fun Y _ k =>
    h _ ((Subrepresentation.subrepresentationSubmoduleOrderIso.symm.isAtom_iff Y.1).2 (isSimpleModule_iff_isAtom.1 Y.2)) k) M.zero_mem fun _ _ => M.add_mem

end ArtinSoluble.X.A12.DefiniteUnitaryTraceFormula
