import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKernel.InertiaLiftStatement
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.InertiaLifting
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroups.ConstantsUnramified
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.CompositumInclusion

noncomputable section

namespace PadicSections
namespace G
namespace TowerKernelAdmissible

open B HR AffineCurveCorrespondences ConstantCompositumTower

theorem inertiaLiftOverCompositum_holds : InertiaLiftOverCompositum := by
  intro p l _ _ hpl ka K _ _ _ _ _ hK X hX E hEfd hEg W hW τ hτ
  have : Algebra.IsAlgebraic (CompositumWithConstants₂ p X.F) (HE.Cl K) := CompositumPlaceCompat.alg p X.F
  have : IsAlgClosure (CompositumWithConstants₂ p X.F) (HE.Cl K) := ⟨inferInstance, inferInstance⟩
  have : Normal (CompositumWithConstants₂ p X.F) (HE.Cl K) := IsAlgClosure.normal (CompositumWithConstants₂ p X.F) (HE.Cl K)
  obtain ⟨s, hsW⟩ := InertiaElementLift.exists_over (F := E) (F' := HE.Cl K) W
  have hsTop : s ≠ ⊤ := by
    rintro rfl
    apply hW
    rw [← hsW]
    ext x
    simp
  have hmemW : ∀ y : E, (y : HE.Cl K) ∈ s ↔ y ∈ W := by
    intro y
    rw [← hsW]
    rfl
  let g0 : HE.Cl K ≃ₐ[CompositumWithConstants₂ p X.F] HE.Cl K := τ.liftNormal (HE.Cl K)
  have hg0 : ∀ y : E, g0 (y : HE.Cl K) = ((τ y : E) : HE.Cl K) :=
    fun y => AlgEquiv.liftNormal_commutes τ (HE.Cl K) y
  have hg0s : ∀ y : E, g0.symm (y : HE.Cl K) = ((τ.symm y : E) : HE.Cl K) := by
    intro y
    rw [AlgEquiv.symm_apply_eq, hg0, AlgEquiv.apply_symm_apply]
  have hKL : ∀ k : K, algebraMap K (HE.Cl K) k ∈ CompositumWithConstants₂ p X.F :=
    fun k => Subfield.subset_closure (Or.inl (X.F.algebraMap_mem k))
  let g0' : HE.GK K := AlgEquiv.ofRingEquiv (f := g0.toRingEquiv) (fun k => g0.commutes ⟨_, hKL k⟩)
  let E' : IntermediateField K (HE.Cl K) :=
    { carrier := E
      mul_mem' := fun ha hb => E.mul_mem ha hb
      one_mem' := E.one_mem
      add_mem' := fun ha hb => E.add_mem ha hb
      zero_mem' := E.zero_mem
      algebraMap_mem' := fun k => E.algebraMap_mem ⟨_, hKL k⟩
      inv_mem' := fun x hx => E.inv_mem hx }
  have hT := decompositionGroupBasics_holds p l hpl ka K hK s hsTop
  have hcond : ∀ z ∈ E', z ∈ s ↔ z ∈ HE.act g0' s := by
    intro z hz
    let zE : E := ⟨z, hz⟩
    change (zE : HE.Cl K) ∈ s ↔ g0.symm (zE : HE.Cl K) ∈ s
    rw [hg0s, hmemW, hmemW]
    have := hτ.1 (τ.symm zE)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this
  obtain ⟨ρ, hρ, hact⟩ := hT.1 E' (HE.act g0' s) hcond
  have hρE : ∀ y : E, ρ (y : HE.Cl K) = y := fun y =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hρ _ y.2
  let i : HE.GK K := ρ * g0'
  have hfixL : ∀ x : CompositumWithConstants₂ p X.F, i x = x := by
    intro x
    change ρ (g0 (algebraMap (CompositumWithConstants₂ p X.F) (HE.Cl K) x)) = x
    rw [g0.commutes]
    exact hρE ⟨_, E.algebraMap_mem x⟩
  have hacti : HE.act i s = s := by
    calc HE.act i s = HE.act ρ (HE.act g0' s) := by ext a; rfl
      _ = s := hact
  refine ⟨i, s, hsW, (hT.2.1 i).2 ⟨hacti, fun c hc => ?_⟩, hfixL, fun y => ?_⟩
  · have hcL : c ∈ CompositumWithConstants₂ p X.F := Subfield.subset_closure (Or.inr hc)
    exact hfixL ⟨c, hcL⟩
  · change ρ (g0 (y : HE.Cl K)) = _
    rw [hg0]
    exact hρE (τ y)

end TowerKernelAdmissible
end G
end PadicSections
