import Gln.AutomorphicForms.GeneralLinear.CharacterExtension.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.Fourier.AbstractSeries

open Complex Filter MeasureTheory
open scoped ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CompactSubgroupCharacterExtension
open GeneralLinearForms.Proofs₂.AdelicFourierSeries

def toC {A : Type} [Monoid A] [TopologicalSpace A] (φ : A →* ℂ) (hc : Continuous φ) (hn : ∀ x, ‖φ x‖ = 1) : A →ₜ* Circle where
  toFun x := ⟨φ x, mem_sphere_zero_iff_norm.2 (hn x)⟩
  map_one' := Circle.ext (map_one φ)
  map_mul' x y := Circle.ext (map_mul φ x y)
  continuous_toFun := Continuous.subtype_mk hc _

section
variable {G H : Type} [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H]

def ExtendableCharacters (f : H →* G) : Subgroup (H →ₜ* Circle) where
  carrier := {ν | ∃ μ : G →ₜ* Circle, ∀ h, ν h = μ (f h)}
  mul_mem' := by
    rintro a b ⟨μ, hμ⟩ ⟨μ', hμ'⟩
    exact ⟨μ * μ', fun h => by rw [ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.mul_apply, hμ, hμ']⟩
  one_mem' := ⟨1, fun _ => rfl⟩
  inv_mem' := by
    rintro a ⟨μ, hμ⟩
    exact ⟨μ⁻¹, fun h => by
      show (a h)⁻¹ = (μ (f h))⁻¹
      rw [hμ]⟩

def cc (f : H →* G) (ξ : Additive (ExtendableCharacters f)) (h : H) : ℂ := ((ξ.toMul.1 h : Circle) : ℂ)

theorem chr (f : H →* G) : Chr (cc f) where
  c ξ := continuous_subtype_val.comp ξ.toMul.1.continuous_toFun
  zero _ := rfl
  add ξ η x := by
    show (((ξ.toMul.1 * η.toMul.1) x : Circle) : ℂ) = _
    rw [ContinuousMonoidHom.mul_apply]; rfl
  nrm ξ x := Circle.norm_coe _
end

section
variable {H : Type} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H]

def mu (H : Type) [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H] : Measure H := Measure.haarMeasure ⊤

instance : IsProbabilityMeasure (mu H) := ⟨by
  have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts H))
  simpa [mu] using this⟩
instance : (mu H).IsHaarMeasure := inferInstanceAs (Measure.haarMeasure _).IsHaarMeasure

theorem intg (F : H → ℂ) (hF : Continuous F) : Integrable F (mu H) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)

theorem mean : Mean fun F : H → ℂ => ∫ x, F x ∂mu H := by
  refine ⟨fun F G hF hG => integral_add (intg F hF) (intg G hG), fun c F => integral_const_mul c F, fun F C h => ?_,
    fun F => integral_conj⟩
  have := norm_integral_le_of_norm_le_const (μ := mu H) (Eventually.of_forall h)
  simpa using this

theorem orth (φ : H → ℂ) (hm : ∀ a b, φ (a * b) = φ a * φ b) (h0 : H) (h : φ h0 ≠ 1) : ∫ x, φ x ∂mu H = 0 := by
  have h1 := integral_mul_left_eq_self (μ := mu H) φ h0
  simp only [hm] at h1
  rw [integral_const_mul] at h1
  have h4 : (φ h0 - 1) * ∫ x, φ x ∂mu H = 0 := by rw [sub_mul, h1, one_mul, sub_self]
  exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 h)

theorem pos (F : H → ℂ) (hF : Continuous F) (h0 : ∫ x, F x * conj (F x) ∂mu H = 0) (x : H) : F x = 0 := by
  have e : (fun x => F x * conj (F x)) = fun x => ((‖F x‖ ^ 2 : ℝ) : ℂ) := by
    funext x; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hi : Integrable (fun x => ‖F x‖ ^ 2) (mu H) := by
    have := (intg (fun x => F x * conj (F x)) (hF.mul (continuous_conj.comp hF))).norm
    simpa [pow_two] using this
  rw [e, integral_complex_ofReal, Complex.ofReal_eq_zero,
    integral_eq_zero_iff_of_nonneg (fun x => by positivity) hi] at h0
  have h1 := (Continuous.ae_eq_iff_eq (f := fun x => ‖F x‖ ^ 2) (g := 0) (mu H) (hF.norm.pow 2) continuous_const).1 h0
  have h2 : ‖F x‖ ^ 2 = 0 := congrFun h1 x
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
end

theorem main : Rx.St_gr → Rx.CompactGroupCharacterExtension := by
  intro hgr G H _ _ _ _ _ _ _ _ _ f χ hf hinj hχ hn
  have : T2Space H := T2Space.of_injective_continuous hinj hf
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  by_contra hne
  have hsep : ∀ x y : H, (∀ ξ, cc f ξ x = cc f ξ y) → x = y := by
    intro x y h
    by_contra hxy
    have hg : f x * (f y)⁻¹ ≠ 1 := fun e => hxy (hinj (mul_inv_eq_one.1 e))
    obtain ⟨φ, hφc, hφn, hφ⟩ := hgr G _ hg
    have h1 := h (Additive.ofMul ⟨toC (φ.comp f) (hφc.comp hf) (fun x => hφn _), toC φ hφc hφn, fun _ => rfl⟩)
    have h2 : φ (f x) = φ (f y) := h1
    apply hφ
    have h0 : φ (f y) ≠ 0 := by rw [← norm_ne_zero_iff, hφn]; exact one_ne_zero
    rw [map_mul, h2, ← map_mul, mul_inv_cancel, map_one]
  have hco : ∀ ξ, (∫ x, χ x * conj (cc f ξ x) ∂mu H) = 0 := by
    intro ξ
    by_contra hξ
    have h1 : ∀ h0, χ h0 * conj (cc f ξ h0) = 1 := by
      intro h0
      by_contra h2
      exact hξ (orth (fun x => χ x * conj (cc f ξ x)) (fun a b => by
        have : cc f ξ (a * b) = cc f ξ a * cc f ξ b := by
          show ((ξ.toMul.1 (a * b) : Circle) : ℂ) = _
          rw [map_mul]; rfl
        rw [this, map_mul, map_mul]; ring) h0 h2)
    obtain ⟨μ, hμ⟩ := ξ.toMul.2
    refine hne ⟨Circle.coeHom.comp μ.toMonoidHom, continuous_subtype_val.comp μ.continuous_toFun,
      fun x => Circle.norm_coe _, ?_⟩
    ext h0
    have h3 : cc f ξ h0 * conj (cc f ξ h0) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, (chr f).nrm]; simp
    have h4 : conj (cc f ξ h0) ≠ 0 := fun e => by rw [e, mul_zero] at h3; exact zero_ne_one h3
    have h5 : cc f ξ h0 = χ h0 := mul_right_cancel₀ h4 (h3.trans (h1 h0).symm)
    rw [← h5]
    show ((μ (f h0) : Circle) : ℂ) = ((ξ.toMul.1 h0 : Circle) : ℂ)
    rw [hμ]
  have key := four_abs (cc f) (chr f) (mean (H := H)) Set.univ isCompact_univ (fun x => ⟨x, trivial, fun _ => rfl⟩)
    (fun ξ hξ => by
      have : ∃ h0, cc f ξ h0 ≠ 1 := by
        by_contra hall
        push Not at hall
        apply hξ
        have : ξ.toMul = 1 := Subtype.ext (ContinuousMonoidHom.ext fun h0 => Circle.ext (hall h0))
        exact this
      obtain ⟨h0, hh⟩ := this
      exact orth (cc f ξ) (fun a b => by
        show ((ξ.toMul.1 (a * b) : Circle) : ℂ) = _
        rw [map_mul]; rfl) h0 hh)
    (by
      have : cc f 0 = fun _ => (1 : ℂ) := funext fun x => (chr f).zero x
      simp [this])
    (fun F hF _ h0 => pos F hF h0) χ hχ (fun x y h => by rw [hsep x y h])
    (by simp only [hco, norm_zero]; exact summable_zero) 1
  simp only [hco, zero_mul, map_one] at key
  exact zero_ne_one (hasSum_zero.unique key)

end GeneralLinearForms.Proofs₂.CompactSubgroupCharacterExtension
