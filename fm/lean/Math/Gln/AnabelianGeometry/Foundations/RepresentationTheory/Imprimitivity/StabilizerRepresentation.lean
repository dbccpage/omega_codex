import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Imprimitivity.System

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix Module

variable {k : Type} [Field k] {G : Type} [Group G] {m : ℕ}
variable (U : G →* Matrix.GeneralLinearGroup (Fin m) k) (K : Subgroup G)
  (W : Submodule k (Fin m → k))

noncomputable def StabilizerActionOnSubspace (hK : ∀ κ : K, ∀ v ∈ W, RepElementLinearEnd U (κ : G) v ∈ W) :
    K →* Module.End k W where
  toFun κ := (RepElementLinearEnd U (κ : G)).restrict (hK κ)
  map_one' := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    simp [LinearMap.restrict_apply, repElementLinearEnd_one]
  map_mul' := by
    intro a b
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    simp [LinearMap.restrict_apply, repElementLinearEnd_mul]

noncomputable def StabilizerMatrixRep (hK : ∀ κ : K, ∀ v ∈ W, RepElementLinearEnd U (κ : G) v ∈ W) :
    K →* Matrix.GeneralLinearGroup (Fin (finrank k W)) k :=
  (Units.map (LinearMap.toMatrixAlgEquiv (Module.finBasis k W)).toRingEquiv.toMonoidHom).comp
    (StabilizerActionOnSubspace U K W hK).toHomUnits

theorem tf_stabilizerMatrixRep_eq_weightedEigenvalueCount [IsAlgClosed k] (N : ℕ) (hN : (N : k) ≠ 0) (hGN : ∀ g : G, g ^ N = 1)
    (t : k → ℂ) (hK : ∀ κ : K, ∀ v ∈ W, RepElementLinearEnd U (κ : G) v ∈ W) (κ : K) :
    tf t (StabilizerMatrixRep U K W hK) κ = WeightedEigenvalueCount N t W (RepElementLinearEnd U (κ : G)) := by
  unfold tf
  have h1 : ((StabilizerMatrixRep U K W hK κ).1 : Matrix _ _ k) =
      LinearMap.toMatrix (Module.finBasis k W) (Module.finBasis k W) (StabilizerActionOnSubspace U K W hK κ) :=
    rfl
  rw [h1, LinearMap.charpoly_toMatrix]
  rw [sum_map_roots_charpoly_eq_weightedEigenvalueCount N hN _ ?_ t]
  · exact weightedEigenvalueCount_top_restrict N t (RepElementLinearEnd U (κ : G)) W (hK κ)
  · rw [← map_pow]
    have : κ ^ N = 1 := Subtype.ext (by simp [hGN])
    rw [this, map_one]

end GreenBrauerCharacters
end G
end PadicSections
