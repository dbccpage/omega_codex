import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.InfiniteImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SurfaceGroups.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProPGroupsOfCurves.SurfaceOrFreeGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProPGroupsOfCurves.FinitelyGeneratedSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProPGroupsOfCurves.InfiniteIndexSubgroupsFree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Subgroup ProPGrothendieck.OpenImageReduction ProPGrothendieck.ProPGroupsOfCurves ProPGrothendieck.MarkedLine
theorem exists_procyclic_containing_finset {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (hQ : OpenImageReduction.IsProSigmaWithOddPrime p {p} Q) (c : OpenImageReduction.IsSurfaceOrFreeProSigma {p} Q) (D : Subgroup Q) (hD : IsClosed (D : Set Q)) (cm : ∀ a ∈ D, ∀ b ∈ D, a * b = b * a) (s : Finset Q) (hs : ∀ x ∈ s, x ∈ D) :
    ∃ z ∈ D, ∀ H : Subgroup Q, IsClosed (H : Set Q) → z ∈ H → ∀ x ∈ s, x ∈ H := by
  have ab : ∀ (G : Type) [Group G] [TopologicalSpace G], (∀ x y : G, x * y = y * x) → ¬ ∃ x y : G, x * y * x⁻¹ * y⁻¹ ∉ primeSetResidualKernel {p} {1} :=
    fun G _ _ h ⟨x, y, n⟩ => n (by rw [h x y]; simp)
  have le : (Subgroup.closure (s : Set Q)).topologicalClosure ≤ D := topologicalClosure_minimal _ ((closure_le _).2 hs) hD
  obtain o | ⟨_, a, b | ⟨z, m, d⟩⟩ := fg_closed_subgroup_open_or_free_or_procyclic df p {p} Q hQ rfl c _ ⟨s, rfl⟩
  · obtain ⟨-, -, u, v⟩ := surfaceOrFreeGroupProperties_of_schreier sc sf p {p} Q hQ c
    have k := fun x m => u ⟨_, o⟩ x fun y n => cm x (le m) y (le n)
    exact (ab Q (fun x y => by simp [u ⟨_, o⟩ x fun v m => by simp [k v m]]) v).elim
  · exact (ab _ (fun x y => Subtype.ext (cm _ (le x.2) _ (le y.2))) (surfaceOrFreeGroupProperties_of_schreier sc sf p {p} _ a (.inr b)).2.2.2).elim
  · exact ⟨z, le m, fun H h1 h2 x n => d H h1 h2 (le_topologicalClosure _ (Subgroup.subset_closure n))⟩
theorem closedAbelianProcyclic_holds : ClosedAbelianProcyclic := by
  rintro p hp K Ω Q _ _ _ _ _ _ _ _ _ M C h h2 ⟨i⟩ ⟨c, hc, hs, hk⟩ ⟨u, v, n⟩ D hD cm
  classical
  have : CharZero K := i.charZero
  have := c.2.2.2.1
  obtain ⟨_, _, hP⟩ := compact_totallyDisconnected_proP_of_qt M (C := C) ⟨hc, hs, hk.ge, hk ▸ normal_map_Nu M C p⟩
  have hQ : OpenImageReduction.IsProSigmaWithOddPrime p {p} Q := ⟨h2, rfl, fun U q a b => by
    obtain ⟨e, he⟩ := exists_index_openSubgroup_eq_pow_of_proP hp.out hP U.toOpenSubgroup
    exact (Nat.prime_dvd_prime_iff_eq a hp.out).1 (a.dvd_of_dvd_pow (he ▸ b))⟩
  have cl : OpenImageReduction.IsSurfaceOrFreeProSigma {p} Q := (proP_surface_or_free_of_nonabelian c ⟨i.comp (IsAlgClosed.lift (R := K) (M := K) (S := algebraicClosure K Ω)).toRingHom⟩ hc hs
    (hk.trans (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp.out).symm) n).imp_right (·.2)
  obtain ⟨z, z1, z2⟩ := hD.isCompact.inter_iInter_nonempty
    (fun y : D × OpenNormalSubgroup Q => QuotientGroup.mk' y.2.toSubgroup ⁻¹' {w | QuotientGroup.mk' y.2.toSubgroup y.1.1 ∈ zpowers w})
    (fun y => ⟨isLocallyConstant_mk_openNormalSubgroup y.2 _ᶜ⟩) fun t => by
      obtain ⟨z, z1, z2⟩ := exists_procyclic_containing_finset hQ cl D hD cm (t.image fun y => y.1.1) (by simp +contextual)
      exact ⟨z, z1, Set.mem_iInter₂.2 fun y m => z2 ((zpowers (QuotientGroup.mk' y.2.toSubgroup z)).comap (QuotientGroup.mk' _)) 
        ⟨isLocallyConstant_mk_openNormalSubgroup y.2 (zpowers (QuotientGroup.mk' y.2.toSubgroup z))ᶜ⟩ (mem_zpowers _) _
        (Finset.mem_image_of_mem _ m)⟩
  refine ⟨z, (closure_minimal (zpowers_le.2 z1) hD).antisymm fun x m => mem_closure_iff.2 fun U o a => ?_⟩
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_coset_subset o a
  obtain ⟨k, e⟩ := Set.mem_iInter.1 z2 (⟨x, m⟩, N)
  exact ⟨z ^ k, hN _ ((map_zpow (QuotientGroup.mk' N.toSubgroup) z k).trans e).symm, k, rfl⟩
end ProPGrothendieck.HyperbolicCurves
