import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.Openness

noncomputable section

namespace PadicSections
namespace G
namespace RestrictionNeighborhoodLift

open IntermediateField

def rsHom (A B C : Type) [Field A] [Field B] [Field C] [Algebra A B] [Algebra B C] [Algebra A C]
    [IsScalarTower A B C] : (C ≃ₐ[B] C) →* (C ≃ₐ[A] C) where
  toFun σ := σ.restrictScalars A
  map_one' := rfl
  map_mul' _ _ := rfl

theorem rsHom_cont (A B C : Type) [Field A] [Field B] [Field C] [Algebra A B] [Algebra B C]
    [Algebra A C] [IsScalarTower A B C] [Algebra.IsAlgebraic B C] :
    Continuous (rsHom A B C) := by
  apply continuous_of_continuousAt_one (rsHom A B C)
  rw [ContinuousAt, map_one]
  intro X hX
  rw [krullTopology_mem_nhds_one_iff] at hX
  obtain ⟨E, hEf, hEX⟩ := hX
  obtain ⟨S, hS⟩ : E.FG := essFiniteType_iff.1 inferInstance
  have hle : ∀ x ∈ E, x ∈ adjoin B (S : Set C) := by
    intro x hx
    rw [← hS] at hx
    exact (adjoin_le_iff (T := (adjoin B (S : Set C)).restrictScalars A)).2
      (subset_adjoin B _) hx
  have : FiniteDimensional B (adjoin B (S : Set C)) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  rw [Filter.mem_map]
  refine Filter.mem_of_superset ((krullTopology_mem_nhds_one_iff B C _).2
    ⟨adjoin B (S : Set C), inferInstance, subset_rfl⟩) ?_
  intro σ hσ
  apply hEX
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  intro x hx
  exact hσ x (hle x hx)

end RestrictionNeighborhoodLift
end G
end PadicSections

namespace PadicSections
namespace G
namespace RestrictionNeighborhoodLift

open IntermediateField GeometricTowerFields

theorem liftNbhd : PadicSections.G.IntegralNeighborhoodOpenness.LiftNbhdP := by
  intro p K _ l S V hV
  classical
  have hLa : Algebra.IsAlgebraic (LL p K) (HE.Cl K) := Algebra.IsAlgebraic.tower_top (K := K) _
  have hLn : Normal (LL p K) (HE.Cl K) := normal_iff.2 fun x =>
    ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  have hTn : Normal (LL p K) (TT p K l S) := by
    unfold TT twT
    exact @IntermediateField.normal_iSup _ _ _ _ _ _ _ (fun E => E.2.2.1.to_normal)
  let P : IntermediateField (LL p K) (HE.Cl K) := perfectClosure (LL p K) (HE.Cl K)
  have : Algebra.IsAlgebraic P (HE.Cl K) := Algebra.IsAlgebraic.tower_top (K := LL p K) P
  have : Algebra.IsSeparable P (HE.Cl K) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Normal P (HE.Cl K) := normal_iff.2 fun x =>
    ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  have : IsGalois P (HE.Cl K) := ⟨⟩
  let fL := rsHom (LL p K) P (HE.Cl K)
  let fK := (rsHom K (LL p K) (HE.Cl K)).comp fL
  let g := (AlgEquiv.restrictNormalHom (F := LL p K) (K₁ := HE.Cl K) (TT p K l S)).comp fL
  have hfLc : Continuous fL := rsHom_cont _ _ _
  have hfKc : Continuous fK := (rsHom_cont K (LL p K) (HE.Cl K)).comp hfLc
  have hgc : Continuous g := (InfiniteGalois.restrictNormalHom_continuous (TT p K l S)).comp hfLc
  have hfix : ∀ (τ : HE.Cl K ≃ₐ[LL p K] HE.Cl K) (x : HE.Cl K), x ∈ P → τ x = x := by
    intro τ x hx
    have h := Subsingleton.elim ((τ : HE.Cl K →ₐ[LL p K] HE.Cl K).comp P.val) P.val
    exact congrArg (fun f => f ⟨x, hx⟩) h
  have hfLs : Function.Surjective fL := fun τ =>
    ⟨{ τ with commutes' := fun r => hfix τ _ r.2 }, AlgEquiv.ext fun _ => rfl⟩
  have hgs : Function.Surjective g :=
    (AlgEquiv.restrictNormalHom_surjective (F := LL p K) (K₁ := TT p K l S) (HE.Cl K)).comp hfLs
  obtain ⟨F, hFf, hFV⟩ := (krullTopology_mem_nhds_one_iff K (HE.Cl K) V).1 hV
  have hWo : IsOpen (F.fixingSubgroup : Set (HE.GK K)) := F.fixingSubgroup_isOpen
  let H : Subgroup (HE.Cl K ≃ₐ[P] HE.Cl K) := F.fixingSubgroup.comap fK
  have hHo : IsOpen (H : Set (HE.Cl K ≃ₐ[P] HE.Cl K)) := hWo.preimage hfKc
  have : Finite (_ ⧸ H) := Subgroup.quotient_finite_of_isOpen H hHo
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let U := H.map g
  have : U.FiniteIndex := ⟨fun h => Subgroup.FiniteIndex.index_ne_zero (H := H)
    (Nat.eq_zero_of_zero_dvd (h ▸ H.index_map_dvd hgs))⟩
  have hHc : IsClosed (H : Set (HE.Cl K ≃ₐ[P] HE.Cl K)) := Subgroup.isClosed_of_isOpen H hHo
  have : Algebra.IsIntegral (LL p K) (TT p K l S) := inferInstance
  have : T2Space (towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S)) := krullTopology_t2
  have hUc : IsClosed (U : Set (towerGaloisGroup₂ (kk p K) (LL p K) (HE.Cl K) l (SL p K S))) := by
    rw [Subgroup.coe_map]
    exact (hHc.isCompact.image hgc).isClosed
  refine ⟨U, (Subgroup.isOpen_of_isClosed_of_finiteIndex U hUc).mem_nhds U.one_mem, ?_⟩
  rintro u ⟨σ, hσ, rfl⟩
  refine ⟨fK σ, hFV hσ, ?_⟩
  intro x
  exact AlgEquiv.restrictNormal_commutes (fL σ) (TT p K l S) x

end RestrictionNeighborhoodLift
end G
end PadicSections
