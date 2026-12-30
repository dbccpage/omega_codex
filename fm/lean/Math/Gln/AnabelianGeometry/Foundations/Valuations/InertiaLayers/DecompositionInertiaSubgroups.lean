import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerSubgroups

noncomputable section

namespace PadicSections
namespace G

open B

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L}

theorem GrdR1Grp_open (N : IntermediateField L (twT k₁ L A l (Set.range S))) [FiniteDimensional L N] :
    IsOpen (grdOneH N : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) :=
  IntermediateField.fixingSubgroup_isOpen N

theorem GrdR1Grp_closed (N : IntermediateField L (twT k₁ L A l (Set.range S))) :
    IsClosed (grdOneH0 (l := l) N : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) :=
  Subgroup.isClosed_topologicalClosure _

theorem GrdR1Grp_le (N : IntermediateField L (twT k₁ L A l (Set.range S))) [FiniteDimensional L N] :
    grdOneH0 (l := l) N ≤ grdOneH N := by
  refine Subgroup.topologicalClosure_minimal _ ?_
    (Subgroup.isClosed_of_isOpen _ (GrdR1Grp_open N))
  rw [Subgroup.closure_le]
  rintro x ((⟨h, hh, rfl⟩ | ⟨a, ha, b, hb, rfl⟩) | ⟨hx, -⟩)
  · exact Subgroup.pow_mem _ hh l
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hb)
      (Subgroup.inv_mem _ ha)) (Subgroup.inv_mem _ hb)
  · exact hx

def grdR1GrpConj (h : towerGaloisGroup₂ k₁ L A l (Set.range S)) (W : towerPlace k₁ L A l (Set.range S)) :
    towerPlace k₁ L A l (Set.range S) :=
  ⟨W.1.comap (h⁻¹ : towerGaloisGroup₂ k₁ L A l (Set.range S)).toRingEquiv.toRingHom, by
      intro htop
      apply W.2.1
      rw [eq_top_iff]
      intro a _
      have h1 : h a ∈ W.1.comap (h⁻¹ : towerGaloisGroup₂ k₁ L A l (Set.range S)).toRingEquiv.toRingHom := by
        rw [htop]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at h1
      change (h⁻¹ : towerGaloisGroup₂ k₁ L A l (Set.range S)) (h a) ∈ W.1 at h1
      rwa [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] at h1,
    fun c => by
      rw [ValuationSubring.mem_comap]
      change (h⁻¹ : towerGaloisGroup₂ k₁ L A l (Set.range S)) (algebraMap L _ (algebraMap k₁ L c)) ∈ W.1
      rw [AlgEquiv.commutes]
      exact W.2.2 c⟩

theorem GrdR1Grp_stab (h x : towerGaloisGroup₂ k₁ L A l (Set.range S)) (W : towerPlace k₁ L A l (Set.range S))
    (hx : x ∈ twStab W) : h * x * h⁻¹ ∈ twStab (grdR1GrpConj h W) := by
  intro a
  change (h⁻¹ : towerGaloisGroup₂ k₁ L A l (Set.range S)) ((h * x * h⁻¹) a) ∈ W.1 ↔
    (h⁻¹ : towerGaloisGroup₂ k₁ L A l (Set.range S)) a ∈ W.1
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply h⁻¹ h, inv_mul_cancel,
    AlgEquiv.one_apply]
  exact hx _

theorem GrdR1Grp_normal (N : IntermediateField L (twT k₁ L A l (Set.range S))) :
    ∀ h ∈ grdOneH N, ∀ k ∈ grdOneH0 (l := l) N, h * k * h⁻¹ ∈ grdOneH0 (l := l) N := by
  intro h hh k hk
  set C := Subgroup.closure ({x | ∃ h ∈ grdOneH N, x = h ^ l} ∪
      {x | ∃ a ∈ grdOneH N, ∃ b ∈ grdOneH N, x = a * b * a⁻¹ * b⁻¹} ∪
      {x | x ∈ grdOneH N ∧ ∃ W : towerPlace k₁ L A l (Set.range S), x ∈ twStab W}) with hC
  have hCc : ∀ y ∈ C, h * y * h⁻¹ ∈ C := by
    intro y hy
    have : C ≤ C.comap (MulAut.conj h).toMonoidHom := by
      rw [hC, Subgroup.closure_le]
      rintro x ((⟨a, ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩) | ⟨hx, W, hW⟩)
      · change h * a ^ l * h⁻¹ ∈ C
        apply Subgroup.subset_closure
        refine Set.mem_union_left _ (Set.mem_union_left _ ?_)
        refine ⟨h * a * h⁻¹, ?_, ?_⟩
        · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hh ha) (Subgroup.inv_mem _ hh)
        · exact conj_pow.symm
      · change h * (a * b * a⁻¹ * b⁻¹) * h⁻¹ ∈ C
        apply Subgroup.subset_closure
        refine Set.mem_union_left _ (Set.mem_union_right _ ?_)
        refine ⟨h * a * h⁻¹, ?_, h * b * h⁻¹, ?_, ?_⟩
        · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hh ha) (Subgroup.inv_mem _ hh)
        · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hh hb) (Subgroup.inv_mem _ hh)
        · group
      · change h * x * h⁻¹ ∈ C
        apply Subgroup.subset_closure
        refine Set.mem_union_right _ ⟨?_, grdR1GrpConj h W, GrdR1Grp_stab h x W hW⟩
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hh hx) (Subgroup.inv_mem _ hh)
    exact this hy
  have hcont : Continuous fun y : towerGaloisGroup₂ k₁ L A l (Set.range S) => h * y * h⁻¹ :=
    (continuous_const.mul continuous_id).mul continuous_const
  change k ∈ closure (C : Set _) at hk
  change h * k * h⁻¹ ∈ closure (C : Set _)
  refine closure_mono ?_ (image_closure_subset_closure_image hcont ⟨k, hk, rfl⟩)
  rintro y ⟨z, hz, rfl⟩
  exact hCc z hz

end G
end PadicSections
