import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.GeometricTower.Statements
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.RestrictionContinuous

noncomputable section

namespace PadicSections
namespace G

open IntermediateField GeometricTowerFields B CurveTraceFormula

theorem exists_open_tower_lift_near_one (p : ℕ) (K : Type) [Field K] (l : ℕ) (L' : IntermediateField K (HE.Cl K))
    [Algebra (kk p K) L'] (SL : Set (B.HPlace (kk p K) L')) :
    ∀ V ∈ nhds (1 : HE.GK K), ∃ U ∈ nhds (1 : towerGaloisGroup₂ (kk p K) L' (HE.Cl K) l SL),
      ∀ u ∈ U, ∃ σ ∈ V, ∀ x : twT (kk p K) L' (HE.Cl K) l SL,
        ((u x : twT (kk p K) L' (HE.Cl K) l SL) : HE.Cl K) = σ (x : HE.Cl K) := by
  intro V hV
  classical
  have hLa : Algebra.IsAlgebraic (L') (HE.Cl K) := Algebra.IsAlgebraic.tower_top (K := K) _
  have hLn : Normal (L') (HE.Cl K) := normal_iff.2 fun x =>
    ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  have hTn : Normal (L') (twT (kk p K) L' (HE.Cl K) l SL) := by
    unfold twT
    exact @IntermediateField.normal_iSup _ _ _ _ _ _ _ (fun E => E.2.2.1.to_normal)
  let P : IntermediateField (L') (HE.Cl K) := perfectClosure (L') (HE.Cl K)
  have : Algebra.IsAlgebraic P (HE.Cl K) := Algebra.IsAlgebraic.tower_top (K := L') P
  have : Algebra.IsSeparable P (HE.Cl K) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Normal P (HE.Cl K) := normal_iff.2 fun x =>
    ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  have : IsGalois P (HE.Cl K) := ⟨⟩
  let fL := RestrictionNeighborhoodLift.rsHom (L') P (HE.Cl K)
  let fK := (RestrictionNeighborhoodLift.rsHom K (L') (HE.Cl K)).comp fL
  let g := (AlgEquiv.restrictNormalHom (F := L') (K₁ := HE.Cl K) (twT (kk p K) L' (HE.Cl K) l SL)).comp fL
  have hfLc : Continuous fL := RestrictionNeighborhoodLift.rsHom_cont _ _ _
  have hfKc : Continuous fK := (RestrictionNeighborhoodLift.rsHom_cont K (L') (HE.Cl K)).comp hfLc
  have hgc : Continuous g := (InfiniteGalois.restrictNormalHom_continuous (twT (kk p K) L' (HE.Cl K) l SL)).comp hfLc
  have hfix : ∀ (τ : HE.Cl K ≃ₐ[L'] HE.Cl K) (x : HE.Cl K), x ∈ P → τ x = x := by
    intro τ x hx
    have h := Subsingleton.elim ((τ : HE.Cl K →ₐ[L'] HE.Cl K).comp P.val) P.val
    exact congrArg (fun f => f ⟨x, hx⟩) h
  have hfLs : Function.Surjective fL := fun τ =>
    ⟨{ τ with commutes' := fun r => hfix τ _ r.2 }, AlgEquiv.ext fun _ => rfl⟩
  have hgs : Function.Surjective g :=
    (AlgEquiv.restrictNormalHom_surjective (F := L') (K₁ := twT (kk p K) L' (HE.Cl K) l SL) (HE.Cl K)).comp hfLs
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
  have : Algebra.IsIntegral (L') (twT (kk p K) L' (HE.Cl K) l SL) := inferInstance
  have : T2Space (towerGaloisGroup₂ (kk p K) (L') (HE.Cl K) l SL) := krullTopology_t2
  have hUc : IsClosed (U : Set (towerGaloisGroup₂ (kk p K) (L') (HE.Cl K) l SL)) := by
    rw [Subgroup.coe_map]
    exact (hHc.isCompact.image hgc).isClosed
  refine ⟨U, (Subgroup.isOpen_of_isClosed_of_finiteIndex U hUc).mem_nhds U.one_mem, ?_⟩
  rintro u ⟨σ, hσ, rfl⟩
  refine ⟨fK σ, hFV hσ, ?_⟩
  intro x
  exact AlgEquiv.restrictNormal_commutes (fL σ) (twT (kk p K) L' (HE.Cl K) l SL) x

end G
end PadicSections
