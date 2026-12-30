import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.FromPresentations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.CosetVanishing

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]

theorem ab_and_fr_of_isOpen {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hP : ProP p F)
    (hS : SurfSys p ⊤ g a b) (V : Subgroup F) (hV : IsOpen (V : Set F)) : HasAbelianisationCoordinates p V ∧ Fr p V :=
  surfaceGroupSecondMoment_holds p F (fun W hW => AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hP ⟨g, a, b, hS⟩ W hW) V hV

theorem exists_open_normal_not_mem_of_ne_one {x : F} (hx : x ≠ 1) :
    ∃ N : Subgroup F, IsOpen (N : Set F) ∧ N.Normal ∧ x ∉ N := by
  have hU : IsOpen ({x}ᶜ : Set F) := isOpen_compl_singleton
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU
    (by simpa [eq_comm] using hx)
  exact ⟨H.toSubgroup, H.isOpen', H.isNormal', fun h => hH h rfl⟩

theorem isOpen_closure_singleton_union (N : Subgroup F) (hN : IsOpen (N : Set F)) (x : F) :
    IsOpen ((Subgroup.closure ({x} ∪ (N : Set F)) : Subgroup F) : Set F) :=
  Subgroup.isOpen_mono (by
    intro y hy; exact Subgroup.subset_closure (Or.inr hy)) hN

theorem exists_isHom_closure_unit_of_not_mem {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hP : ProP p F)
    (hS : SurfSys p ⊤ g a b) (N : Subgroup F) (hNo : IsOpen (N : Set F)) (hNn : N.Normal)
    {x : F} (hx : x ∉ N) :
    ∃ lam, IsHom p (Subgroup.closure ({x} ∪ (N : Set F))) lam ∧
      ¬ ‖lam x‖ ≤ (p : ℝ) ^ (-((1 : ℕ) : ℤ)) := by
  have hVo := isOpen_closure_singleton_union N hNo x
  have hAb := (ab_and_fr_of_isOpen p hP hS _ hVo).1
  have h2 := (AbsoluteGrothendieck.SecondMomentDistributions.MM.levelSubgroup_closure_subset_and_coset_notMem p hP N hNo hNn x hx hAb).2 x (by simp [N.one_mem])
  have hxV : x ∈ Subgroup.closure ({x} ∪ (N : Set F)) := Subgroup.subset_closure (Or.inl rfl)
  by_contra hcon
  apply h2
  refine ⟨hxV, fun lam hlam => ?_⟩
  by_contra h
  exact hcon ⟨lam, hlam, h⟩

theorem torsion_eq_one_of_pow_eq_one_of_surfSys {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hP : ProP p F)
    (hS : SurfSys p ⊤ g a b) (x : F) (n : ℕ) (hn : 0 < n) (hxn : x ^ n = 1) : x = 1 := by
  by_contra hx
  obtain ⟨N, hNo, hNn, hxN⟩ := exists_open_normal_not_mem_of_ne_one hx
  obtain ⟨lam, hlam, hl⟩ := exists_isHom_closure_unit_of_not_mem p hP hS N hNo hNn hxN
  have hxV : x ∈ Subgroup.closure ({x} ∪ (N : Set F)) := Subgroup.subset_closure (Or.inl rfl)
  have h1 := AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_pow₂ p hlam hxV n
  rw [hxn, AbsoluteGrothendieck.SecondMomentDistributions.MM.isHom_map_one₂ p hlam] at h1
  have h0 : lam x = 0 := by
    have hn' : (n : ℤ_[p]) ≠ 0 := by exact_mod_cast hn.ne'
    exact (mul_eq_zero.1 h1.symm).resolve_left hn'
  apply hl
  rw [h0, norm_zero]
  positivity

end

theorem surfaceGroupTorsionFree_holds : surfaceGroupTorsionFree p := by
  intro F _ _ _ _ _ _ g a b hP hS x n hn hxn
  exact torsion_eq_one_of_pow_eq_one_of_surfSys p hP hS x n hn hxn

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic
