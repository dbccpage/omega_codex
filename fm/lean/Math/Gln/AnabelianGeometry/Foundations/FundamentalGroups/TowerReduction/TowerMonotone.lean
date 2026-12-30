import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B

theorem twUnramOff_mono {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {S S' : Set (HPlace k L)} (h : S ⊆ S') (E : IntermediateField L A)
    (hE : twUnramOff k L A S E) : twUnramOff k L A S' E := by
  intro W hW hk hnot
  refine hE W hW hk fun ⟨V, hV, hWV⟩ => hnot ⟨V, h hV, hWV⟩

theorem twT_mono₂ {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l : ℕ) {S S' : Set (HPlace k L)} (h : S ⊆ S') : twT k L A l S ≤ twT k L A l S' := by
  unfold twT
  refine iSup_le fun E => ?_
  exact le_iSup_of_le ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.1, twUnramOff_mono h _ E.2.2.2.2⟩ le_rfl

theorem exists_towerGalois_apply_hom_eq {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (hAc : IsAlgClosed A) (hLA : Algebra.IsAlgebraic L A)
    (l : ℕ) {S S' : Set (HPlace k L)} (h : S ⊆ S') (ψ0 : twT k L A l S →+* twT k L A l S')
    (hψ : ∀ a : L, ψ0 (algebraMap L _ a) = algebraMap L _ a) :
    ∃ τ : towerGaloisGroup₂ k L A l S', ∀ y : twT k L A l S, ((τ (ψ0 y) : twT k L A l S') : A) = (y : A) := by
  classical
  have hle : twT k L A l S ≤ twT k L A l S' := twT_mono₂ (k := k) (A := A) l h
  have : IsAlgClosure L A := ⟨hAc, hLA⟩
  have : Normal L A := IsAlgClosure.normal L A
  have : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  have : IsGalois L (twT k L A l S') := isGalois_proLTower k L A l S'
  let φ0 : twT k L A l S →ₐ[L] twT k L A l S' := { ψ0 with commutes' := hψ }
  let φ : twT k L A l S →ₐ[L] A := (twT k L A l S').val.comp φ0
  have hr : φ.fieldRange ≤ twT k L A l S :=
    (IntermediateField.normal_iff_forall_fieldRange_le.1 inferInstance) φ
  have hmem : ∀ y : twT k L A l S, φ y ∈ (twT k L A l S).toSubalgebra := fun y => hr ⟨y, rfl⟩
  let ψ : twT k L A l S →ₐ[L] twT k L A l S := φ.codRestrict (twT k L A l S).toSubalgebra hmem
  have hbij : Function.Bijective ψ := Algebra.IsAlgebraic.algHom_bijective ψ
  let ψe : twT k L A l S ≃ₐ[L] twT k L A l S := AlgEquiv.ofBijective ψ hbij
  let _ : Algebra (twT k L A l S) (twT k L A l S') :=
    (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower L (twT k L A l S) (twT k L A l S') :=
    IsScalarTower.of_algebraMap_eq fun a => rfl
  refine ⟨ψe.symm.liftNormal (twT k L A l S'), fun y => ?_⟩
  have h1 : ψ0 y = algebraMap (twT k L A l S) (twT k L A l S') (ψe y) := by
    apply Subtype.ext
    change ((ψ0 y : twT k L A l S') : A) = ((IntermediateField.inclusion hle (ψe y) : twT k L A l S') : A)
    rw [IntermediateField.coe_inclusion]
    change ((ψ0 y : twT k L A l S') : A) = ((ψ y : twT k L A l S) : A)
    rw [AlgHom.coe_codRestrict]
    rfl
  rw [h1, AlgEquiv.liftNormal_commutes, AlgEquiv.symm_apply_apply]
  change ((IntermediateField.inclusion hle y : twT k L A l S') : A) = _
  rw [IntermediateField.coe_inclusion]

end G
end PadicSections
