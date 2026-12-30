import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwists.AutomorphismExtension

namespace PadicSections
namespace G
namespace NormalClosureRestriction

open IntermediateField

variable {k L : Type} [Field k] [Field L] [Algebra k L] (K0 : IntermediateField k L)

noncomputable abbrev NormalClosureInAlgClosure : IntermediateField K0 (AlgebraicClosure L) :=
  normalClosure K0 L (AlgebraicClosure L)

theorem coe_algebraMap_NC (y : L) :
    ((algebraMap L (NormalClosureInAlgClosure K0) y : NormalClosureInAlgClosure K0) : AlgebraicClosure L) = algebraMap L (AlgebraicClosure L) y :=
  rfl

variable [FiniteDimensional K0 L] [Algebra.IsSeparable K0 L]

instance normalClosure_finiteDimensional : FiniteDimensional K0 (NormalClosureInAlgClosure K0) := inferInstance

theorem isGalois_NC : IsGalois K0 (NormalClosureInAlgClosure K0) := by
  have : Algebra.IsAlgebraic K0 (AlgebraicClosure L) := Algebra.IsAlgebraic.trans K0 L _
  have : IsAlgClosure K0 (AlgebraicClosure L) := ⟨inferInstance, inferInstance⟩
  have : ∀ f : L →ₐ[K0] AlgebraicClosure L, Algebra.IsSeparable K0 f.fieldRange := fun f =>
    Algebra.IsSeparable.of_algHom K0 L (AlgEquiv.ofInjectiveField f).symm.toAlgHom
  have h : Algebra.IsSeparable K0
      (⨆ f : L →ₐ[K0] AlgebraicClosure L, f.fieldRange : IntermediateField K0 _) := inferInstance
  rw [← normalClosure_def] at h
  exact ⟨⟩

theorem apply_mem_NC_of_stable (ρ : AlgebraicClosure L ≃+* AlgebraicClosure L) (σ : L ≃+* L)
    (hρ : ∀ y, ρ (algebraMap L (AlgebraicClosure L) y) = algebraMap L (AlgebraicClosure L) (σ y))
    (h1 : ∀ x ∈ K0, σ x ∈ K0) (h2 : ∀ x ∈ K0, σ.symm x ∈ K0) :
    ∀ z ∈ NormalClosureInAlgClosure K0, ρ z ∈ NormalClosureInAlgClosure K0 := by
  let N' : IntermediateField K0 (AlgebraicClosure L) :=
    { (NormalClosureInAlgClosure K0).toSubfield.comap ρ.toRingHom with
      algebraMap_mem' := fun a => by
        change ρ (algebraMap K0 (AlgebraicClosure L) a) ∈ NormalClosureInAlgClosure K0
        rw [IsScalarTower.algebraMap_apply K0 L (AlgebraicClosure L), hρ]
        have : algebraMap L (AlgebraicClosure L) (σ (algebraMap K0 L a)) =
            algebraMap K0 (AlgebraicClosure L) ⟨σ a, h1 _ a.2⟩ := by
          rw [IsScalarTower.algebraMap_apply K0 L (AlgebraicClosure L)]; rfl
        rw [this]; exact (NormalClosureInAlgClosure K0).algebraMap_mem _ }
  have hle : NormalClosureInAlgClosure K0 ≤ N' := by
    rw [NormalClosureInAlgClosure, normalClosure_def]
    refine iSup_le fun f => ?_
    rintro _ ⟨y, rfl⟩
    let g : L →ₐ[K0] AlgebraicClosure L :=
      { toRingHom := ρ.toRingHom.comp (f.toRingHom.comp σ.symm.toRingHom)
        commutes' := fun a => by
          have ha : σ.symm (algebraMap K0 L a) = algebraMap K0 L ⟨σ.symm a, h2 _ a.2⟩ := rfl
          simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
            MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
            RingEquiv.coe_toRingHom, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
          rw [ha, f.commutes, IsScalarTower.algebraMap_apply K0 L (AlgebraicClosure L), hρ,
            IsScalarTower.algebraMap_apply K0 L (AlgebraicClosure L)]
          congr 1
          change σ (σ.symm (a : L)) = a
          simp }
    have : ρ (f y) = g (σ y) := by
      change ρ (f y) = ρ (f (σ.symm (σ y))); simp
    change ρ (f y) ∈ NormalClosureInAlgClosure K0
    rw [this]
    exact g.fieldRange_le_normalClosure ⟨σ y, rfl⟩
  exact fun z hz => hle hz

noncomputable def normalClosureRestrict (ρ : AlgebraicClosure L ≃+* AlgebraicClosure L) (σ : L ≃+* L)
    (hρ : ∀ y, ρ (algebraMap L (AlgebraicClosure L) y) = algebraMap L (AlgebraicClosure L) (σ y))
    (h1 : ∀ x ∈ K0, σ x ∈ K0) (h2 : ∀ x ∈ K0, σ.symm x ∈ K0) : NormalClosureInAlgClosure K0 ≃+* NormalClosureInAlgClosure K0 where
  toFun z := ⟨ρ z, apply_mem_NC_of_stable K0 ρ σ hρ h1 h2 z z.2⟩
  invFun z := ⟨ρ.symm z, apply_mem_NC_of_stable K0 ρ.symm σ.symm (fun y => by
      rw [RingEquiv.symm_apply_eq, hρ, RingEquiv.apply_symm_apply])
      (by simpa using h2) (by simpa using h1) z z.2⟩
  left_inv z := by ext; simp
  right_inv z := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp

theorem normalClosureRestrict_coe (ρ : AlgebraicClosure L ≃+* AlgebraicClosure L) (σ : L ≃+* L)
    (hρ : ∀ y, ρ (algebraMap L (AlgebraicClosure L) y) = algebraMap L (AlgebraicClosure L) (σ y))
    (h1 : ∀ x ∈ K0, σ x ∈ K0) (h2 : ∀ x ∈ K0, σ.symm x ∈ K0) (z : NormalClosureInAlgClosure K0) :
    ((normalClosureRestrict K0 ρ σ hρ h1 h2 z : NormalClosureInAlgClosure K0) : AlgebraicClosure L) = ρ z := rfl

theorem normalClosureRestrict_alg (ρ : AlgebraicClosure L ≃+* AlgebraicClosure L) (σ : L ≃+* L)
    (hρ : ∀ y, ρ (algebraMap L (AlgebraicClosure L) y) = algebraMap L (AlgebraicClosure L) (σ y))
    (h1 : ∀ x ∈ K0, σ x ∈ K0) (h2 : ∀ x ∈ K0, σ.symm x ∈ K0) (y : L) :
    normalClosureRestrict K0 ρ σ hρ h1 h2 (algebraMap L (NormalClosureInAlgClosure K0) y) = algebraMap L (NormalClosureInAlgClosure K0) (σ y) := by
  apply Subtype.ext
  rw [normalClosureRestrict_coe, coe_algebraMap_NC, coe_algebraMap_NC, hρ]

end NormalClosureRestriction
end G
end PadicSections
