module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open AbcNumberFields.Preliminaries₃

def ThetaSymmetry.refl (g M : ℕ) : ThetaSymmetry g M where
  map := fun x => x
  contDiffOn := contDiffOn_id
  mapsTo := fun _ h => h
  surjOn := fun y hy => ⟨y, hy, rfl⟩
  act := fun τ => τ
  factor := fun _ => 1
  baseMatrix_map := fun _ => rfl
  map_none := fun _ => (mul_one _).symm
  factor_ne_zero := fun _ _ => one_ne_zero
  perm := Equiv.refl _
  classPerm := Equiv.refl _
  exponent := fun _ => 0
  volumeExponent := 0
  gradientExponent := 0
  inQuarterClass := fun _ _ h => h
  sameParity := fun _ _ h => h
  thetaConstant_eq := fun _ _ _ => by simp
  gradientDeterminant_eq := fun _ _ _ => by simp
  det_fderiv := fun _ => by simp

theorem ThetaSymmetry.siegel_act {M : ℕ} (Γ : ThetaSymmetry g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) : Siegel (Γ.act τ) := by
  obtain ⟨x, hx, -⟩ := exists_baseOpen hτ 1
  have h : Siegel (baseMatrix (Γ.map x.1)) := Γ.mapsTo x.2
  rwa [Γ.baseMatrix_map x, hx] at h

def ThetaSymmetry.comp {M : ℕ} (Γ₂ Γ₁ : ThetaSymmetry g M) : ThetaSymmetry g M where
  map := Γ₂.map ∘ Γ₁.map
  contDiffOn := Γ₂.contDiffOn.comp Γ₁.contDiffOn Γ₁.mapsTo
  mapsTo := Γ₂.mapsTo.comp Γ₁.mapsTo
  surjOn := Γ₂.surjOn.comp Γ₁.surjOn
  act := Γ₂.act ∘ Γ₁.act
  factor := fun τ => Γ₁.factor τ * Γ₂.factor (Γ₁.act τ)
  baseMatrix_map := fun x => by
    have h : baseMatrix (Γ₂.map (Γ₁.map x.1)) = Γ₂.act (baseMatrix (Γ₁.map x.1)) :=
      Γ₂.baseMatrix_map ⟨Γ₁.map x.1, Γ₁.mapsTo x.2⟩
    rw [Function.comp_apply, h, Γ₁.baseMatrix_map x, Function.comp_apply]
  map_none := fun x => by
    have h : Γ₂.map (Γ₁.map x.1) none = Γ₁.map x.1 none * Γ₂.factor (baseMatrix (Γ₁.map x.1)) :=
      Γ₂.map_none ⟨Γ₁.map x.1, Γ₁.mapsTo x.2⟩
    rw [Function.comp_apply, h, Γ₁.map_none x, Γ₁.baseMatrix_map x, mul_assoc]
  factor_ne_zero := fun τ hτ => mul_ne_zero (Γ₁.factor_ne_zero τ hτ) (Γ₂.factor_ne_zero _ (Γ₁.siegel_act hτ))
  perm := Γ₁.perm.trans Γ₂.perm
  classPerm := Γ₁.classPerm.trans Γ₂.classPerm
  exponent := fun a => Γ₁.exponent a + Γ₂.exponent (Γ₁.perm a)
  volumeExponent := Γ₁.volumeExponent + Γ₂.volumeExponent
  gradientExponent := Γ₁.gradientExponent + Γ₂.gradientExponent
  inQuarterClass := fun a s h => Γ₂.inQuarterClass _ _ (Γ₁.inQuarterClass a s h)
  sameParity := fun a b h => Γ₂.sameParity _ _ (Γ₁.sameParity a b h)
  thetaConstant_eq := fun τ hτ a => by
    rw [Γ₁.thetaConstant_eq τ hτ a, Γ₂.thetaConstant_eq _ (Γ₁.siegel_act hτ) (Γ₁.perm a)]
    simp only [Function.comp_apply, Equiv.trans_apply, pow_add]
    ring
  gradientDeterminant_eq := fun τ hτ E => by
    have hE : (Γ₁.perm.trans Γ₂.perm) ∘ E = Γ₂.perm ∘ (Γ₁.perm ∘ E) := rfl
    rw [Γ₁.gradientDeterminant_eq τ hτ E, Γ₂.gradientDeterminant_eq _ (Γ₁.siegel_act hτ) (Γ₁.perm ∘ E), hE]
    simp only [Function.comp_apply, Finset.sum_add_distrib, pow_add, mul_pow]
    ring
  det_fderiv := fun x => by
    have hd₁ : DifferentiableAt ℂ Γ₁.map x.1 :=
      (Γ₁.contDiffOn.differentiableOn (by simp)).differentiableAt ((baseOpen g).isOpen.mem_nhds x.2)
    have hd₂ : DifferentiableAt ℂ Γ₂.map (Γ₁.map x.1) :=
      (Γ₂.contDiffOn.differentiableOn (by simp)).differentiableAt
        ((baseOpen g).isOpen.mem_nhds (Γ₁.mapsTo x.2))
    have h₂ : LinearMap.det (fderiv ℂ Γ₂.map (Γ₁.map x.1) : (BaseIndex g → ℂ) →ₗ[ℂ] BaseIndex g → ℂ) =
        levelRoot M ^ Γ₂.volumeExponent * Γ₂.factor (baseMatrix (Γ₁.map x.1)) ^ (2 * g + 3) :=
      Γ₂.det_fderiv ⟨Γ₁.map x.1, Γ₁.mapsTo x.2⟩
    rw [fderiv_comp x.1 hd₂ hd₁, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, h₂, Γ₁.det_fderiv x,
      Γ₁.baseMatrix_map x]
    simp only [pow_add, mul_pow]
    ring

theorem ThetaSymmetry.refl_act (g M : ℕ) : (ThetaSymmetry.refl g M).act = fun τ => τ := rfl

theorem ThetaSymmetry.comp_act {M : ℕ} (Γ₂ Γ₁ : ThetaSymmetry g M) : (Γ₂.comp Γ₁).act = Γ₂.act ∘ Γ₁.act := rfl

end AbcNumberFields.ThetaHeights
