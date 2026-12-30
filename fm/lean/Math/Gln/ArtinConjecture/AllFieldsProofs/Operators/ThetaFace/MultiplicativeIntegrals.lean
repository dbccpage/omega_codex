import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.AdicIntegral
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Function Set
namespace ArtinAllFieldsProofs.MultiplicativeIntegralUnit
open ArtinAllFields.Cx (integ)
open ArtinAllFields.Cx.Lc
open ArtinAllFields.Kron (IsDist IsTest)
open ArtinAllFields.EF.Op

variable {Z B : Type} [CommGroup Z] [TopologicalSpace Z] [ContinuousMul Z] [CompactSpace Z] [T2Space Z] [CommRing B]

theorem isUnit_integ_of_mul {κ : Set Z → B} (hκ : IsUnitDist κ) {χ : Z → B} (sm : IsLocallyConstant χ)
    (one : χ 1 = 1) (mul : ∀ z w, χ (z * w) = χ z * χ w) : IsUnit (integ κ χ) := by
  obtain ⟨κ', d', e⟩ := hκ.inv
  have d := hκ.dist
  have hc : IsSch (univ : Set Z) χ := ⟨sm, .of_compactSpace _, subset_univ _⟩
  have sch2 {f : Z → B} (h : IsLocallyConstant f) : IsSch (univ : Set (Z × Z)) fun q => f (q.1 * q.2) :=
    ⟨h.comp_continuous (by fun_prop), .of_compactSpace _, subset_univ _⟩
  have key {f : Z → B} (h : IsSch (univ : Set Z) f) : (integ κ fun z => integ κ' fun x => f (z * x)) = f 1 := by
    refine LocalMeasure.isSchwartz_induction₂ (P := fun f => (integ κ fun z => integ κ' fun x => f (z * x)) = f 1) h
      (fun f g hf hg a b => ?_) fun U w t => ?_
    · rw [funext fun z => integ_add d' (LocalMeasure.isSchwartz_prodMk_right (sch2 hf.smooth) z) (LocalMeasure.isSchwartz_prodMk_right (sch2 hg.smooth) z),
        integ_add d (LocalMeasure.isSchwartz_integ d' (sch2 hf.smooth)) (LocalMeasure.isSchwartz_integ d' (sch2 hg.smooth)), a, b]
    · have hU : IsClopen U := t.isClopen
      have g : IsSch (univ : Set Z) fun z => κ' ((z * ·) ⁻¹' U) := by
        have h1 := (IsSch.ite (O := (univ : Set Z)) t (1 : B)).smooth
        have h2 : (fun z => integ κ' fun x => if z * x ∈ U then (1 : B) else 0) = fun z => κ' ((z * ·) ⁻¹' U) := funext fun z => by
          simpa using integ_ite d'.empty ((z * ·) ⁻¹' U) (1 : B)
        exact h2 ▸ LocalMeasure.isSchwartz_integ d' (sch2 h1)
      rw [show (fun z => integ κ' fun x => if z * x ∈ U then w else 0) = fun z => LinearMap.mulRight B w (κ' ((z * ·) ⁻¹' U)) from
        funext fun z => integ_ite d'.empty ((z * ·) ⁻¹' U) w, integ_map d g (LinearMap.mulRight B w), e U hU]
      by_cases h1 : (1 : Z) ∈ U <;> simp [h1]
  have h2 := key hc
  rw [show (fun z => integ κ' fun x => χ (z * x)) = fun z => χ z * integ κ' χ from
    funext fun z => by simp only [mul]; exact integ_smul d' hc (χ z)] at h2
  rw [show (fun z => χ z * integ κ' χ) = fun z => LinearMap.mulRight B (integ κ' χ) (χ z) from rfl,
    integ_map d hc (LinearMap.mulRight B (integ κ' χ)), one] at h2
  exact .of_mul_eq_one _ h2

theorem integ_units_smul {Y Y' R : Type} [TopologicalSpace Y'] [CommRing R] {μ : Set Y → R} {μ' : Set Y' → R} {σ : Y → Y'} (u : ℤˣ)
    (e : ∀ U, IsClopen U → μ (σ ⁻¹' U) = u • μ' U) {f : Y' → R} (hf : IsLocallyConstant f) : integ μ (f ∘ σ) = u • integ μ' f := by
  have step (w : R) : μ ((f ∘ σ) ⁻¹' {w}) • w = u • (μ' (f ⁻¹' {w}) • w) := by
    rw [preimage_comp, e (f ⁻¹' {w}) (hf.isClopen_fiber w), smul_assoc]
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [one_smul] at step ⊢
    exact finsum_congr step
  · simp only [integ, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] at step ⊢
    rw [← finsum_neg_distrib]
    exact finsum_congr step

end ArtinAllFieldsProofs.MultiplicativeIntegralUnit
