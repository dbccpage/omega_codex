import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProPGroupsOfCurves
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SurfaceAndFreeGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SurfaceOpenSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SchreierFormula

noncomputable section
namespace ProPGrothendieck.ProPGroupsOfCurves
open Subgroup ProPGrothendieck.OpenImageReduction
theorem fg_closed_subgroup_open_or_free_or_procyclic (df : InfiniteIndexSubgroupsFree) : OpenImageReduction.ForallProfiniteGroups₂ fun p _ P Q _ _ _ => P = {p} → IsSurfaceOrFreeProSigma P Q → ∀ N : Subgroup Q, IsTopologicallyFinitelyGenerated₃ N → IsOpen (N : Set Q) ∨ CompactSpace N ∧ IsProSigmaWithOddPrime p P N ∧
    ((∃ (r : ℕ) (a : Fin r → N), FeS P a) ∨ ∃ z ∈ N, ∀ D : Subgroup Q, IsClosed (D : Set Q) → z ∈ D → N ≤ D) := by
  intro p _ P Q _ _ _ _ _ _ hQ e c N t
  refine or_iff_not_imp_left.2 fun o => ?_
  obtain ⟨r, a, h⟩ := df p P Q hQ e c N t o
  have : CompactSpace N := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by obtain ⟨s, rfl⟩ := t; exact isClosed_topologicalClosure _))
  have hN : IsProSigmaWithOddPrime p P N := ⟨hQ.1, hQ.2.1, fun U q u v => by
    obtain ⟨O, o1, o2⟩ := isOpen_induced_iff.1 U.isOpen
    obtain ⟨W, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o1 (o2.ge (one_mem U))
    exact hQ.2.2 W q u (v.trans ((index_dvd_of_le (H := W.toSubgroup.subgroupOf N) fun x m => o2.le (w m)).trans (relIndex_dvd_index_of_normal ..)))⟩
  refine ⟨‹_›, hN, (le_or_gt 2 r).imp (fun u => ⟨r, a, u, h⟩) fun u => ?_⟩
  obtain ⟨z, hz⟩ : ∃ z : N, ∀ i, a i = z := by
    obtain _ | _ | r := r
    · exact ⟨1, fun i => i.elim0⟩
    · exact ⟨a 0, fun i => congrArg a (Fin.fin_one_eq_zero i)⟩
    · omega
  exact ⟨z, z.2, fun D d m y n => ProSigmaFreeGroups.mem_of_isClosed_of_free_generators_mem h hN.2.2 (D.subgroupOf N) (d.preimage continuous_subtype_val) (fun i => hz i ▸ m) ⟨y, n⟩⟩
theorem fg_subgroup_trichotomy_of_infiniteIndexSubgroupsFree (df : InfiniteIndexSubgroupsFree) : AbelianImagesAreCyclic := by
  classical
  intro p _ P Q _ _ _ _ _ _ hQ e c
  have ab : ∀ (G : Type) [Group G] [TopologicalSpace G], (∀ x y : G, x * y = y * x) → ¬ ∃ x y : G, x * y * x⁻¹ * y⁻¹ ∉ primeSetResidualKernel {p} {1} :=
    fun G _ _ h ⟨x, y, n⟩ => n (by rw [h x y]; simp)
  refine ⟨fun F _ _ _ _ w w1 ⟨s, hs⟩ w2 => ?_, fun N t ⟨x, x1, y, y1, n⟩ => (fg_closed_subgroup_open_or_free_or_procyclic df p P Q hQ e c N t).imp_right fun ⟨_, a, b⟩ => ⟨a, b.resolve_right fun ⟨z, _, d⟩ => ?_⟩⟩
  · have cl : ∀ H : Subgroup F, IsClosed (H : Set F) → IsClosed (H.map w : Set Q) := fun H h => (h.isCompact.image w1).isClosed
    have cm : ∀ x ∈ w.range, ∀ y ∈ w.range, x * y = y * x := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      simpa using w2 x y
    obtain o | ⟨_, a, b | ⟨_, ⟨z, rfl⟩, d⟩⟩ := fg_closed_subgroup_open_or_free_or_procyclic df p P Q hQ e c w.range ⟨s.image w, le_antisymm (by
      rintro _ ⟨x, rfl⟩
      exact topologicalClosure_minimal _ (t := comap w (Subgroup.closure (s.image w : Set Q)).topologicalClosure) ((closure_le _).2 fun y m => le_topologicalClosure _ (subset_closure (Finset.mem_image_of_mem w m)))
        ((isClosed_topologicalClosure _).preimage w1) (hs.le trivial)) (topologicalClosure_minimal _ ((closure_le _).2 (by simp [Set.subset_def]))
          (w.range_eq_map ▸ cl ⊤ isClosed_univ))⟩
    · obtain ⟨-, -, u, v⟩ := surfaceOrFreeGroupProperties_of_schreier sc sf p P Q hQ c
      have k := fun x m => u ⟨_, o⟩ x (cm x m)
      exact (ab Q (fun x y => by simp [u ⟨_, o⟩ x fun v m => by simp [k v m]]) v).elim
    · exact (ab _ (fun x y => Subtype.ext (cm _ x.2 _ y.2)) (surfaceOrFreeGroupProperties_of_schreier sc sf p P _ a (.inr b)).2.2.2).elim
    · refine ⟨z, top_unique fun x _ => ?_⟩
      have l := le_topologicalClosure (w.ker ⊔ zpowers z)
      rw [← comap_map_eq_self (le_sup_left.trans l)]
      exact d _ (cl _ (isClosed_topologicalClosure _)) ⟨z, l (mem_sup_right (mem_zpowers z)), rfl⟩ ⟨x, rfl⟩
  · have k : ∀ u : Q, u * z = z * u → ∀ v ∈ N, u * v = v * u := fun u m v h => mem_centralizer_singleton_iff.1 (d (centralizer {u})
      (by convert isClosed_eq (f := (· * u)) (g := (u * ·)) (by fun_prop) (by fun_prop); ext; exact mem_centralizer_singleton_iff)
      (mem_centralizer_singleton_iff.2 m.symm) h) |>.symm
    exact n (k x (k z rfl x x1).symm y y1)
end ProPGrothendieck.ProPGroupsOfCurves
