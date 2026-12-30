import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.ProcyclicBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.Defs
namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem exists_unit_hom_eq_mul_of_cyc_eq {W : Subgroup F} {l0 : F → ℤ_[p]} (hl0 : IsHom p W l0) {y γ : F}
    (hyγ : Cyc y = Cyc γ) (hW : Cyc γ ≤ W) (hu : IsUnit (l0 γ)) :
    ∃ w : ℤ_[p]ˣ, ∀ (H : Subgroup F) (l : F → ℤ_[p]), Cyc γ ≤ H → IsHom p H l →
      l y = w * l γ := by
  have hyW : Cyc y ≤ W := hyγ ▸ hW
  have hγy : γ ∈ Cyc y := hyγ ▸ cyc_self γ
  have n1 := norm_hom_le_of_mem_cyc p hl0 hyW γ hγy
  have n2 : ‖l0 γ‖ = 1 := PadicInt.isUnit_iff.1 hu
  have huy : IsUnit (l0 y) :=
    PadicInt.isUnit_iff.2 (le_antisymm (PadicInt.norm_le_one _) (n2 ▸ n1))
  refine ⟨huy.unit * hu.unit⁻¹, fun H l hH hl => ?_⟩
  have e := isHom_proportional_on_cyc₂ p hl hl0 hH hW y (hyγ ▸ cyc_self y)
  have e2 : (hu.unit : ℤ_[p]) * (hu.unit⁻¹ : ℤ_[p]ˣ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  simp only [Units.val_mul, IsUnit.unit_spec] at e2 ⊢
  linear_combination (↑hu.unit⁻¹ : ℤ_[p]) * e - l y * e2

theorem mul_comm_of_mem_cyc₂ [T2Space F] {c x : F} (hx : x ∈ Cyc c) : x * c = c * x := by
  have hcl : IsClosed {z : F | z * c = c * z} :=
    isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  have hsub : ((Subgroup.zpowers c : Subgroup F) : Set F) ⊆ {z : F | z * c = c * z} := by
    rintro z ⟨n, rfl⟩
    exact ((Commute.refl c).zpow_left n).eq
  have hts : (Cyc c : Set F) ⊆ closure (Subgroup.zpowers c : Set F) := by
    rw [Cyc, Subgroup.topologicalClosure_coe]
  exact closure_minimal hsub hcl (hts hx)
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
