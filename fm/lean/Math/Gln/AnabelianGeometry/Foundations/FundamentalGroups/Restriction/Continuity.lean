import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G
namespace RestrictionExistence₂

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem normal_unramifiedTower (l : ℕ) (S : Set (HPlace k L)) : Normal L (twT k L A l S) := by
  unfold twT
  have : ∀ E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E}, Normal L E.1 :=
    fun E => by have := E.2.2.1; infer_instance
  infer_instance

theorem unramifiedTower_le_of_subset (l : ℕ) {S₀ S₁ : Set (HPlace k L)} (h : S₀ ⊆ S₁) :
    twT k L A l S₀ ≤ twT k L A l S₁ := by
  unfold twT
  refine iSup_le fun E => ?_
  refine le_iSup_of_le (f := fun E : {E : IntermediateField L A // FiniteDimensional L E ∧
      IsGalois L E ∧ (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S₁ E} => E.1)
    ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.1, ?_⟩ le_rfl
  intro W hW hk hnot
  exact E.2.2.2.2 W hW hk (fun ⟨V, hV, hc⟩ => hnot ⟨V, h hV, hc⟩)

theorem continuous_restrictNormalHom_krull {F E K : Type} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K]
    [Algebra E K] [IsScalarTower F E K] [Normal F E] :
    Continuous (AlgEquiv.restrictNormalHom (F := F) (K₁ := K) E) := by
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro N hN
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨E₀, hE₀, hO⟩ := hN
  let E' : IntermediateField F K := E₀.map (IsScalarTower.toAlgHom F E K)
  have : FiniteDimensional F E' :=
    Module.Finite.equiv (IntermediateField.equivMap E₀ (IsScalarTower.toAlgHom F E K)).toLinearEquiv
  apply mem_nhds_iff.mpr
  refine ⟨E'.fixingSubgroup, ?_, E'.fixingSubgroup_isOpen, E'.fixingSubgroup.one_mem⟩
  intro x hx
  apply hO
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hx ⊢
  intro y hy
  apply (algebraMap E K).injective
  have := AlgEquiv.restrictNormal_commutes x E y
  rw [show (AlgEquiv.restrictNormalHom E x) y = x.restrictNormal E y from rfl, this]
  exact hx _ ⟨y, hy, rfl⟩

end RestrictionExistence₂
end G
end PadicSections
