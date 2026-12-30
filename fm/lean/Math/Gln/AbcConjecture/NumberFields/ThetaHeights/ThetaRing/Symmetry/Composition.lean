module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Forms
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.ReductionAndIntegrality

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

def ThetaSymmetry.compose {M : ℕ} (Γ Γ' : ThetaSymmetry g M) : ThetaSymmetry g M :=
  have hact : ∀ τ, Siegel τ → Siegel (Γ'.act τ) := fun τ hτ => by
    obtain ⟨y, hy, -⟩ := exists_baseOpen hτ 1
    rw [← hy, ← Γ'.baseMatrix_map y]
    exact Γ'.mapsTo y.2
  { map := Γ.map ∘ Γ'.map
    contDiffOn := Γ.contDiffOn.comp Γ'.contDiffOn Γ'.mapsTo
    mapsTo := Γ.mapsTo.comp Γ'.mapsTo
    surjOn := Γ.surjOn.comp Γ'.surjOn
    act := Γ.act ∘ Γ'.act
    factor τ := Γ'.factor τ * Γ.factor (Γ'.act τ)
    baseMatrix_map := fun x => by
      rw [Function.comp_apply, Γ.baseMatrix_map ⟨Γ'.map x.1, Γ'.mapsTo x.2⟩, Γ'.baseMatrix_map x,
        Function.comp_apply]
    map_none := fun x => by
      have h := Γ.map_none ⟨Γ'.map x.1, Γ'.mapsTo x.2⟩
      dsimp only at h
      rw [Function.comp_apply, h, Γ'.map_none x, Γ'.baseMatrix_map x, mul_assoc]
    factor_ne_zero := fun τ hτ => mul_ne_zero (Γ'.factor_ne_zero τ hτ) (Γ.factor_ne_zero _ (hact τ hτ))
    perm := Γ'.perm.trans Γ.perm
    classPerm := Γ'.classPerm.trans Γ.classPerm
    exponent a := Γ'.exponent a + Γ.exponent (Γ'.perm a)
    volumeExponent := Γ'.volumeExponent + Γ.volumeExponent
    gradientExponent := Γ'.gradientExponent + Γ.gradientExponent
    inQuarterClass := fun a s h => Γ.inQuarterClass _ _ (Γ'.inQuarterClass a s h)
    sameParity := fun a b h => Γ.sameParity _ _ (Γ'.sameParity a b h)
    thetaConstant_eq := fun τ hτ a => by
      rw [Γ'.thetaConstant_eq τ hτ a, Γ.thetaConstant_eq _ (hact τ hτ), Equiv.trans_apply,
        Function.comp_apply, pow_add]
      ring
    gradientDeterminant_eq := fun τ hτ E => by
      rw [Γ'.gradientDeterminant_eq τ hτ E, Γ.gradientDeterminant_eq _ (hact τ hτ), Function.comp_apply,
        Finset.sum_add_distrib]
      have hp : Γ.perm ∘ Γ'.perm ∘ E = (Γ'.perm.trans Γ.perm) ∘ E := rfl
      have hs : ∑ i, Γ.exponent ((Γ'.perm ∘ E) i) = ∑ i, Γ.exponent (Γ'.perm (E i)) := rfl
      rw [hp, hs, pow_add, pow_add, pow_add, mul_pow]
      ring
    det_fderiv := fun x => by
      have h := fderiv_comp x.1
        ((Γ.contDiffOn.contDiffAt ((baseOpen g).isOpen.mem_nhds (Γ'.mapsTo x.2))).differentiableAt (by simp))
        ((Γ'.contDiffOn.contDiffAt ((baseOpen g).isOpen.mem_nhds x.2)).differentiableAt (by simp))
      rw [h, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, Γ'.det_fderiv x,
        Γ.det_fderiv ⟨Γ'.map x.1, Γ'.mapsTo x.2⟩, Γ'.baseMatrix_map x, pow_add, mul_pow]
      ring }

theorem ThetaSymmetry.comp_pullback {M : ℕ} (Γ Γ' : ThetaSymmetry g M) (F : BaseRing g) :
    (Γ.compose Γ').pullback F = Γ'.pullback (Γ.pullback F) :=
  rfl

private theorem levelRoot_ne_zero (M : ℕ) : levelRoot M ≠ 0 := exp_ne_zero _

theorem ThetaSymmetry.pullback_injective {M : ℕ} (Γ : ThetaSymmetry g M) : Function.Injective Γ.pullback := by
  refine (injective_iff_map_eq_zero Γ.pullback).2 fun G hG => ?_
  obtain ⟨t, ht⟩ := nonempty_setOf_siegel (g := g)
  let x : baseOpen g := ⟨fun o => o.elim 0 t, ht⟩
  have hd : (fderiv ℂ Γ.map x.1).det ≠ 0 := by
    change LinearMap.det (fderiv ℂ Γ.map x.1 : (BaseIndex g → ℂ) →ₗ[ℂ] BaseIndex g → ℂ) ≠ 0
    rw [Γ.det_fderiv x]
    exact mul_ne_zero (pow_ne_zero _ (levelRoot_ne_zero M)) (pow_ne_zero _ (Γ.factor_ne_zero _ x.2))
  have hs : HasStrictFDerivAt Γ.map
      ((fderiv ℂ Γ.map x.1).toContinuousLinearEquivOfDetNeZero hd : _ →L[ℂ] _) x.1 := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (Γ.contDiffOn.contDiffAt ((baseOpen g).isOpen.mem_nhds x.2)).hasStrictFDerivAt (by simp)
  have hn := hs.map_nhds_eq_of_equiv
  have hz : ∀ᶠ y in nhds x.1, smoothRing.extend G (Γ.map y) = 0 := by
    filter_upwards [(baseOpen g).isOpen.mem_nhds x.2] with y hy
    rw [smoothRing.extend_coe G ⟨Γ.map y, Γ.mapsTo hy⟩]
    exact congrArg (fun H : BaseRing g => H.1 ⟨y, hy⟩) hG
  have hz' : ∀ᶠ z in nhds (Γ.map x.1), smoothRing.extend G z = 0 := by
    rw [← hn]
    exact hz
  refine smoothRing.eq_zero_of_eventually_eq_zero
    (fun y hy z hz a b ha hb hab => convex_setOf_siegel hy hz ha hb hab) G ⟨Γ.map x.1, Γ.mapsTo x.2⟩ ?_
  rw [nhds_subtype_eq_comap, Filter.eventually_comap]
  filter_upwards [hz'] with z hz y hy
  rw [← smoothRing.extend_coe G y, hy]
  exact hz

theorem ThetaSymmetry.isFormOfDegree_pullback {M d : ℕ} (Γ : ThetaSymmetry g M) {F : BaseRing g}
    (hF : IsFormOfDegree d F) : IsFormOfDegree d (Γ.pullback F) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun τ => Γ.factor τ ^ d * f (Γ.act τ), fun x => ?_⟩
  change F.1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ = _
  have h := hf ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  dsimp only at h
  rw [h, Γ.map_none x, Γ.baseMatrix_map x, mul_pow, mul_assoc]

theorem ThetaSymmetry.norm_thetaNull_map {M : ℕ} (Γ : ThetaSymmetry g M) (x : baseOpen g) :
    ‖fun a => (thetaNull M a).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩‖ = ‖fun a => (thetaNull M a).1 x‖ := by
  have hr : ‖levelRoot M‖ = 1 := by
    have h : 2 * Real.pi * I / (8 * (M : ℂ) ^ 2) = ((2 * Real.pi / (8 * (M : ℝ) ^ 2) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [levelRoot, h, norm_exp_ofReal_mul_I]
  have he : ∀ a, ‖(thetaNull M a).1 x‖ =
      ‖(thetaNull M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩‖ := fun a => by
    have h := congrArg (fun H : BaseRing g => H.1 x) (Γ.thetaNull_eq a)
    change (thetaNull M a).1 x =
      levelRoot M ^ Γ.exponent a * (thetaNull M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ at h
    rw [h, norm_mul, norm_pow, hr, one_pow, one_mul]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun a => ?_)
  · have hb := he (Γ.perm.symm b)
    rw [Equiv.apply_symm_apply] at hb
    rw [← hb]
    exact norm_le_pi_norm (fun a => (thetaNull M a).1 x) _
  · rw [he a]
    exact norm_le_pi_norm (fun a => (thetaNull M a).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩) _

end AbcNumberFields.ThetaHeights
