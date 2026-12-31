import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.HodgeTateDescent.NearbyFixedVector
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.HodgeTateDescent.TraceOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.HodgeTateDescent.Restriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.HodgeTateDescent.OpenSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement02

namespace AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
noncomputable section
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FreeProPHodgeTateWeights

variable {p : ℕ} [Fact p.Prime]

theorem padicInertiaSubgroup_normal : (padicInertiaSubgroup p).Normal := by
  constructor
  intro i hi σ
  refine mem_padicInertiaSubgroup_of_fixes_primeToPRootsOfUnity _ fun a ha => ?_
  obtain ⟨m, hm0, hpm, ham⟩ := ha
  have hb : σ⁻¹ a ∈ padicPrimeToPRootsOfUnity p := ⟨m, hm0, hpm, by rw [← map_pow, ham, map_one]⟩
  have hi' : i (σ⁻¹ a) = σ⁻¹ a := padicInertiaSubgroup_fix_K0 ⟨i, hi⟩ _ (IntermediateField.subset_adjoin _ _ hb)
  simp only [AlgEquiv.mul_apply, hi']
  exact AlgEquiv.apply_symm_apply σ a

theorem compact_of_open {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (S : Subgroup G) (hS : IsOpen (S : Set G)) : CompactSpace S :=
  isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen S hS).isCompact

def almostFixingSubgroup {X K : Type} [NormedAddCommGroup X] [NormedSpace ℂ_[p] X] [IsUltrametricDist X] [Group K]
    [TopologicalSpace K] (A : semilinearIsometricAction ℂ_[p] X K) (ψ : X) (η : ℝ) (hη : 0 ≤ η) : Subgroup K where
  carrier := {σ | ‖A.a σ ψ - ψ‖ ≤ η}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    have e : A.a (a * b) ψ - ψ = A.a a (A.a b ψ - ψ) + (A.a a ψ - ψ) := by
      rw [semilinearIsometricAction_map_sub, A.a_mul]; abel
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [A.a_norm]; exact hb) ha)
  one_mem' := by
    simp only [Set.mem_ofPred_eq, semilinearIsometricAction_one, sub_self, norm_zero]; exact hη
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have e : A.a a⁻¹ ψ - ψ = A.a a⁻¹ (ψ - A.a a ψ) := by
      rw [semilinearIsometricAction_map_sub, ← A.a_mul, inv_mul_cancel, semilinearIsometricAction_one]
    rw [e, A.a_norm, norm_sub_rev]; exact ha

theorem isOpen_almostFixingSubgroup {X K : Type} [NormedAddCommGroup X] [NormedSpace ℂ_[p] X] [IsUltrametricDist X] [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K] (A : semilinearIsometricAction ℂ_[p] X K) (ψ : X) (η : ℝ) (hη : 0 < η) :
    IsOpen (almostFixingSubgroup A ψ η hη.le : Set K) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
    ((isOpen_lt ((A.cont ψ).sub continuous_const).norm continuous_const).mem_nhds ?_) fun σ (hσ : ‖A.a σ ψ - ψ‖ < η) =>
      show ‖A.a σ ψ - ψ‖ ≤ η from le_of_lt hσ)
  show ‖A.a 1 ψ - ψ‖ < η
  rw [semilinearIsometricAction_one, sub_self, norm_zero]; exact hη

end
end AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
