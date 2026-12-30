import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShellUnfolding.ShellFunction
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.UnipotentIntegralSwap
variable {x : LF} {n : ℕ}
open ArtinGalois.ShellFunctionIntegrals

def pt (j : Fin 4) (z : ℂ) : ℝ≥0∞ :=
  ![ENNReal.ofReal z.re, ENNReal.ofReal (-z.re), ENNReal.ofReal z.im, ENNReal.ofReal (-z.im)] j

def comb (e : Fin 4 → ℝ) : ℂ := ((e 0 - e 1 : ℝ) : ℂ) + ((e 2 - e 3 : ℝ) : ℂ) * I

theorem pt_meas (j : Fin 4) : Measurable (pt j) := by
  fin_cases j
  · exact Complex.measurable_re.ennreal_ofReal
  · exact Complex.measurable_re.neg.ennreal_ofReal
  · exact Complex.measurable_im.ennreal_ofReal
  · exact Complex.measurable_im.neg.ennreal_ofReal

theorem pt_zero (j : Fin 4) : pt j 0 = 0 := by fin_cases j <;> simp [pt]

theorem pt_le (j : Fin 4) (z : ℂ) : pt j z ≤ ‖z‖ₑ := by
  rw [← ofReal_norm]
  fin_cases j
  · exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (Complex.abs_re_le_norm z))
  · exact ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (Complex.abs_re_le_norm z))
  · exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (Complex.abs_im_le_norm z))
  · exact ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans (Complex.abs_im_le_norm z))

theorem integral_comb {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℂ} (hF : Integrable F μ) :
    ∫ a, F a ∂μ = comb (fun j => (∫⁻ a, pt j (F a) ∂μ).toReal) := by
  rw [← integral_re_add_im hF, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hF.re,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hF.im]
  simp [comb, pt]

theorem iter_comb {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [SFinite μ] [SFinite ν] (h : X → Y → ℂ) (hm : Measurable (Function.uncurry h))
    (hf : ∫⁻ x, ∫⁻ y, ‖h x y‖ₑ ∂ν ∂μ ≠ ∞) :
    ∫ x, ∫ y, h x y ∂ν ∂μ = comb (fun j => (∫⁻ x, ∫⁻ y, pt j (h x y) ∂ν ∂μ).toReal) := by
  have h1 : ∫⁻ z, ‖Function.uncurry h z‖ₑ ∂μ.prod ν = ∫⁻ x, ∫⁻ y, ‖h x y‖ₑ ∂ν ∂μ :=
    lintegral_prod _ hm.enorm.aemeasurable
  have hI : Integrable (Function.uncurry h) (μ.prod ν) :=
    ⟨hm.aestronglyMeasurable, by
      show ∫⁻ z, ‖Function.uncurry h z‖ₑ ∂μ.prod ν < ∞
      rw [h1]; exact hf.lt_top⟩
  have h2 := integral_prod (Function.uncurry h) hI
  simp only [Function.uncurry_apply_pair] at h2
  rw [← h2, integral_comb hI]
  congr 1; funext j
  rw [lintegral_prod (fun z => pt j (Function.uncurry h z)) ((pt_meas j).comp hm).aemeasurable]
  rfl

theorem comb_smul (c : ℝ) (e : Fin 4 → ℝ) : (c : ℂ) * comb e = comb (fun j => c * e j) := by
  unfold comb; push_cast; ring

theorem tsum_comb {β : Type*} (e : β → Fin 4 → ℝ) (h : ∀ j, Summable (fun b => e b j)) :
    ∑' b, comb (e b) = comb (fun j => ∑' b, e b j) := by
  unfold comb
  have s1 := (h 0).sub (h 1)
  have s2 := (h 2).sub (h 3)
  rw [Summable.tsum_add (Complex.summable_ofReal.2 s1) ((Complex.summable_ofReal.2 s2).mul_right I),
    tsum_mul_right, ← Complex.ofReal_tsum, ← Complex.ofReal_tsum, (h 0).tsum_sub (h 1), (h 2).tsum_sub (h 3)]

theorem shell_weight_pos (a : Fin n → ℤ) : 0 < wtR x a :=
  Finset.prod_pos fun i _ => zpow_pos (show (0 : ℝ) < SymplecticTransfer.qv x.v from SymplecticTransfer.residueCard_pos₃ x.v) _

theorem wt_eq (a : Fin n → ℤ) : wt x a = (wtR x a : ℂ) := by
  simp [wt, wtR]

variable {m : ℕ}

theorem lintegral_single_shell (D : Ms x) (G : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K → ℝ≥0∞) (a : Fin (m + 1) → ℤ)
    (hz : ∀ b, b ≠ a → ∀ (v : Fin (m + 1 - 1) → x.K) (k : RamanujanSelberg.KO x.v (m + 1)),
      G (uL (n := m + 1) v * (pw D b * k.1.val)) = 0) :
    iwasawaLintegral D (fun M => ∫⁻ v, G (uL (n := m + 1) v * M) ∂Measure.pi fun _ => D.dx) =
      ENNReal.ofReal (wtR x a) * ∫⁻ k, ∫⁻ v, G (uL (n := m + 1) v * (pw D a * k.1.val))
        ∂(Measure.pi fun _ => D.dx) ∂D.dk (m + 1) := by
  unfold iwasawaLintegral
  rw [tsum_eq_single a]
  · rfl
  · intro b hb
    have : ∀ (k : RamanujanSelberg.KO x.v (m + 1)), (∫⁻ v, G (uL (n := m + 1) v *
        (diagonal (fun i => (D.ϖ ^ b i).val) * k.1.val)) ∂Measure.pi fun _ => D.dx) = 0 := fun k => by
      simp only [show ∀ v, G (uL (n := m + 1) v * (diagonal (fun i => (D.ϖ ^ b i).val) * k.1.val)) = 0
        from fun v => hz b hb v k, lintegral_zero]
    simp only [this, lintegral_zero, mul_zero]

end ArtinGaloisProofs.UnipotentIntegralSwap
