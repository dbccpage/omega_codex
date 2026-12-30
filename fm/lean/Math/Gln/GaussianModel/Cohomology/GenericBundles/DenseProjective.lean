import Gln.GaussianModel.Cohomology.Rank.Main
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Pencil

namespace GaussianCohomology.Angles

open CategoryTheory Limits RamanujanBound

variable {R : Type} [Ring R] [Norm R] [Neumann R]

theorem null_iff {M N : ModuleCat.{0} R} (f : M ⟶ N) : (BigLength.null R).isoModSerre f ↔ moduleLength R f.hom.ker = 0 ∧ moduleLength R (N ⧸ f.hom.range) = 0 :=
  and_congr (objectLength_congr (ModuleCat.kernelIsoKer f)).congr_left (objectLength_congr (ModuleCat.cokernelIsoRangeQuotient f)).congr_left

theorem elen_eq_of_isoModSerre_null {M N : ModuleCat.{0} R} {f : M ⟶ N} (h : (BigLength.null R).isoModSerre f) : elen M = elen N := by
  have a := elength_add _ (ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel (kernel.ι f)))
  have b := elength_add _ (ShortComplex.ShortExact.mk (ShortComplex.exact_kernel (cokernel.π f)))
  rw [a, b, show elen _ = 0 from h.1, show elen (cokernel f) = 0 from h.2, zero_add, add_zero]
  exact objectLength_congr (Abelian.coimageIsoImage f)

instance split : FormsAsCovers.Hall.Angles.Split R := ⟨fun M _ => by
  classical
  obtain ⟨s, h⟩ := zorn_subset {s : Set (Submodule R M) | sSupIndep s ∧ ∀ A ∈ s, Module.Projective R A} fun c h k =>
    ⟨⋃₀ c, ⟨iSupIndep_sUnion_of_directed k.directedOn fun _ m => (h m).1, fun A ⟨_, m, n⟩ => (h m).2 A n⟩, fun _ => Set.subset_sUnion_of_mem⟩
  have (A : s) := h.1.2 A A.2
  refine ⟨.of R (Π₀ A : s, A.1), ModuleCat.ofHom (DFinsupp.lsum ℕ fun A : s => A.1.subtype), inferInstance, (null_iff _).2 ⟨?_, ?_⟩⟩
  · rw [ModuleCat.hom_ofHom, LinearMap.ker_eq_bot.2 ((sSupIndep_iff s).1 h.1.1).dfinsupp_lsum_injective]
    exact elength_zero (ModuleCat.isZero_of_subsingleton _)
  rw [ModuleCat.hom_ofHom, ← Submodule.iSup_eq_range_dfinsupp_lsum, ← sSup_eq_iSup']
  by_contra n
  obtain ⟨A, -, _, pos⟩ := exists_subspace (pos_iff_ne_zero.2 n)
  obtain ⟨g, e⟩ := Module.projective_lifting_property (sSup s).mkQ A.subtype (Submodule.mkQ_surjective _)
  have z (x) (m : g x ∈ sSup s) : x = 0 := Subtype.ext (congr($e x).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 m))
  have d : Disjoint g.range (sSup s) := Submodule.disjoint_def.2 (by rintro _ ⟨x, rfl⟩ m; rw [z x m, map_zero])
  have m : g.range ∈ s := h.mem_of_prop_insert ⟨fun B m => by
    obtain rfl | n := eq_or_ne B g.range
    · exact d.mono_right (sSup_le_sSup (by grind))
    replace m := m.resolve_left n
    exact ((h.1.1 m).disjoint_sup_right_of_disjoint_sup_left (d.symm.mono_left (sup_le (le_sSup m) (sSup_le_sSup Set.sdiff_subset)))).mono_right
      (by rw [sup_comm, ← sSup_insert]; exact sSup_le_sSup (by grind)),
    Set.forall_mem_insert.2 ⟨.of_equiv (.ofInjective g ((injective_iff_map_eq_zero g).2 fun x k => z x (k ▸ zero_mem _))), h.1.2⟩⟩
  have := subsingleton_of_forall_eq 0 fun x => z x (le_sSup m ⟨x, rfl⟩)
  exact pos.ne' (elength_zero (ModuleCat.isZero_of_subsingleton _))⟩

end GaussianCohomology.Angles
