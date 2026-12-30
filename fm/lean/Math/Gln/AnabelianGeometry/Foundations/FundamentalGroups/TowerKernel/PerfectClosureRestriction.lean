import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKernel.FirstInclusion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.FiniteOrbits

noncomputable section

namespace PadicSections
namespace G
namespace TowerKernelAdmissible

open B HR AffineCurveCorrespondences ConstantCompositumTower TowerPreservesConstants IntermediateField

theorem galois_fixes_perfectClosure (E : Type) [Field E] (τ : HE.GK E) (x : HE.Cl E)
    (hx : x ∈ perfectClosure E (HE.Cl E)) : τ x = x := by
  have h := Subsingleton.elim ((τ : HE.Cl E →ₐ[E] HE.Cl E).comp (perfectClosure E (HE.Cl E)).val)
    (perfectClosure E (HE.Cl E)).val
  exact congrArg (fun g => g ⟨x, hx⟩) h

def RestrictFromPerfectClosure (K : Type) [Field K] :
    (HE.Cl K ≃ₐ[perfectClosure K (HE.Cl K)] HE.Cl K) →* HE.GK K :=
  { toFun := fun σ => σ.restrictScalars K
    map_one' := rfl
    map_mul' := fun _ _ => rfl }

theorem continuous_restrictFromPerfectClosure (K : Type) [Field K] : Continuous (RestrictFromPerfectClosure K) := by
  let P : IntermediateField K (HE.Cl K) := perfectClosure K (HE.Cl K)
  haveI : Algebra.IsAlgebraic P (HE.Cl K) := Algebra.IsAlgebraic.tower_top (K := K) P
  apply continuous_of_continuousAt_one (RestrictFromPerfectClosure K)
  rw [ContinuousAt, map_one]
  intro A hA
  rw [krullTopology_mem_nhds_one_iff] at hA
  obtain ⟨L, hLf, hLA⟩ := hA
  obtain ⟨S, hS⟩ : L.FG := essFiniteType_iff.1 inferInstance
  have hle : ∀ x ∈ L, x ∈ adjoin P (S : Set (HE.Cl K)) := by
    intro x hx
    rw [← hS] at hx
    exact (adjoin_le_iff (T := (adjoin P (S : Set (HE.Cl K))).restrictScalars K)).2
      (subset_adjoin P _) hx
  have : FiniteDimensional P (adjoin P (S : Set (HE.Cl K))) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  rw [Filter.mem_map]
  refine Filter.mem_of_superset ((krullTopology_mem_nhds_one_iff P (HE.Cl K) _).2
    ⟨adjoin P (S : Set (HE.Cl K)), inferInstance, subset_rfl⟩) ?_
  intro σ hσ
  apply hLA
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  intro x hx
  exact hσ x (hle x hx)

end TowerKernelAdmissible
end G
end PadicSections
