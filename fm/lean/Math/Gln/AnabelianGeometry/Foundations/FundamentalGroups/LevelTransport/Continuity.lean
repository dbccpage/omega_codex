import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalFunctionField.MobiusCoordinateStatement

noncomputable section

namespace PadicSections
namespace G
namespace GaloisGroupTransportContinuity

open scoped Topology

theorem cont_of_stab {G K L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field K] [Field L] [Algebra K L] (f : G →* (L ≃ₐ[K] L))
    (h : ∀ x : L, {g : G | f g x = x} ∈ 𝓝 (1 : G)) : Continuous f := by
  refine continuous_of_continuousAt_one f ?_
  intro U hU
  rw [map_one] at hU
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff K L U).1 hU
  have := hE
  let b := Module.finBasis K E
  have hI : (⋂ i, {g : G | f g (b i : L) = (b i : L)}) ∈ 𝓝 (1 : G) :=
    Filter.iInter_mem.2 fun i => h _
  refine Filter.mem_map.2 (Filter.mem_of_superset hI ?_)
  intro g hg
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hg
  apply hEU
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hlin : ((f g).toLinearMap ∘ₗ E.val.toLinearMap) = E.val.toLinearMap :=
    b.ext fun i => by simpa using hg i
  have := LinearMap.congr_fun hlin ⟨x, hx⟩
  simpa using this

end GaloisGroupTransportContinuity

theorem galois_group_transport : PadicSections.G.AlgebraicClosureTransport := by
  intro E E' _ _ M e
  have : IsAlgClosure M (HE.Cl E) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := E) M⟩
  let φ : HE.Cl E' ≃+* HE.Cl E := IsAlgClosure.equivOfEquiv (HE.Cl E') (HE.Cl E) e
  have hφ : ∀ x : E', φ (algebraMap E' (HE.Cl E') x) = (e x : HE.Cl E) := fun x =>
    (IsAlgClosure.equivOfEquiv_algebraMap (HE.Cl E') (HE.Cl E) e x).trans rfl
  have hsymm : ∀ (m : HE.Cl E) (hm : m ∈ M), φ.symm m = algebraMap E' (HE.Cl E') (e.symm ⟨m, hm⟩) := by
    intro m hm
    rw [RingEquiv.symm_apply_eq, hφ]
    simp
  have hfix : ∀ (σ : HE.GK E'), ∀ m ∈ M, φ (σ (φ.symm m)) = m := by
    intro σ m hm
    rw [hsymm m hm, AlgEquiv.commutes, hφ]
    simp
  let fwd : HE.GK E' → HE.GK E := fun σ =>
    AlgEquiv.ofRingEquiv (f := φ.symm.trans (σ.toRingEquiv.trans φ)) (fun y =>
      hfix σ _ (M.algebraMap_mem y))
  have fwd_apply : ∀ σ x, fwd σ x = φ (σ (φ.symm x)) := fun _ _ => rfl
  have fwd_mem : ∀ σ, fwd σ ∈ M.fixingSubgroup := by
    intro σ
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro m hm
    exact hfix σ m hm
  have hbwd : ∀ (τ : M.fixingSubgroup) (x : E'),
      φ.symm (τ.1 (φ (algebraMap E' (HE.Cl E') x))) = algebraMap E' (HE.Cl E') x := by
    intro τ x
    rw [hφ, (IntermediateField.mem_fixingSubgroup_iff _ _).1 τ.2 _ (e x).2,
      RingEquiv.symm_apply_eq, hφ]
  let bwd : M.fixingSubgroup → HE.GK E' := fun τ =>
    AlgEquiv.ofRingEquiv (f := φ.trans (τ.1.toRingEquiv.trans φ.symm)) (fun x => hbwd τ x)
  have coe_weightBlockSumMap : ∀ τ x, bwd τ x = φ.symm (τ.1 (φ x)) := fun _ _ => rfl
  let Φ : HE.GK E' ≃* M.fixingSubgroup :=
    { toFun := fun σ => ⟨fwd σ, fwd_mem σ⟩
      invFun := bwd
      left_inv := fun σ => by
        apply AlgEquiv.ext; intro x
        simp [coe_weightBlockSumMap, fwd_apply]
      right_inv := fun τ => by
        apply Subtype.ext; apply AlgEquiv.ext; intro x
        simp [coe_weightBlockSumMap, fwd_apply]
      map_mul' := fun σ σ' => by
        apply Subtype.ext; apply AlgEquiv.ext; intro x
        simp [fwd_apply, AlgEquiv.mul_apply] }
  refine ⟨φ, hφ, Φ, ?_, ?_, ?_⟩
  · apply continuous_induced_rng.2
    refine GaloisGroupTransportContinuity.cont_of_stab ((M.fixingSubgroup.subtype).comp Φ.toMonoidHom) ?_
    intro x
    have hopen := stabilizer_isOpen_of_isIntegral (K := E') (φ.symm x)
    refine Filter.mem_of_superset (hopen.mem_nhds (by simp)) ?_
    intro σ hσ
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at hσ
    show φ (σ (φ.symm x)) = x
    rw [hσ]; simp
  · refine GaloisGroupTransportContinuity.cont_of_stab Φ.symm.toMonoidHom ?_
    intro x
    have hopen := (stabilizer_isOpen_of_isIntegral (K := E) (φ x)).preimage
      (continuous_subtype_val (p := fun g : HE.GK E => g ∈ M.fixingSubgroup))
    refine Filter.mem_of_superset (hopen.mem_nhds (by simp)) ?_
    intro τ hτ
    simp only [Set.mem_preimage, SetLike.mem_coe, MulAction.mem_stabilizer_iff,
      AlgEquiv.smul_def] at hτ
    show φ.symm (τ.1 (φ x)) = x
    rw [hτ]; simp
  · intro σ x
    show φ (σ x) = φ (σ (φ.symm (φ x)))
    simp

end G
end PadicSections
