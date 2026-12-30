import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnFourierInversion.WeightFourierTransform
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a5x_four
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF SymplecticTransfer LocalHarmonicAnalysis.WeilRepresentationPresentation AdelicSymplecticBasics

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : QS G)

theorem splitQuotientMeasure_pi (m : ℕ) : (Measure.pi fun _ : Fin m => Q.splitQuotientMeasure) =
    ((‖(2 : Q.x.K) * Q.dv‖ ^ (-(1 / 2 : ℝ))).toNNReal ^ m) • μv Q m := by
  rw [← pi_smul_meas]
  congr 1

theorem four : XFour := by
  unfold XFour FourSt
  intro F k _ _ _ _ _ G Q n r j h2r hr0 hrj hjn hnjr _
  refine ⟨r, fun η hη1 hη2 g₁ g₂ h U ξ ζ₁ ζ₂ => ?_⟩
  obtain ⟨c0, hC⟩ := exists_conductor (v := Q.w) Q.D.ψ Q.D.cont Q.D.ne
  have hC' : Cond (v := Q.w) Q.D.ψ c0 := hC
  have hA0 : 0 < j - 1 + r - n + 1 := by omega
  have hAB : j - 1 + r - n + 1 + (n - j) = r := by omega
  have dM : (Q.upperLeftEmbedSplit (j - 1 + r - n + 1) r (Q.uT U) * g₁.val).det ≠ 0 := by
    rw [det_mul, det_upperLeftEmbedSplit, one_mul]; exact g₁.det_ne_zero
  let M₁ : GL (Fin r) Q.x.K := Matrix.GeneralLinearGroup.mkOfDetNeZero _ dM
  let Hf : (Fin (j - 1 + r - n + 1) → Q.x.K) → ℂ := fun s => ∫ e, g0 Q hAB η M₁.val g₂.val ζ₁ ζ₂
    (fun i => -ξ i - (if i.val + 1 = j - 1 + r - n + 1 then 2 * Q.dv else 0)) (s, e) ∂((μv Q r).prod (μv Q (n - j)))
  have hG : ∀ c, ColumnMoveWeight Q n r j h η g₁.val g₂.val U ξ ζ₁ ζ₂ c =
      ((‖(2 : Q.x.K) * Q.dv‖ ^ r : ℝ) : ℂ) * ∫ s, Hf s * (Q.D.ψ (-(s ⬝ᵥ c)) : ℂ) ∂μv Q (j - 1 + r - n + 1) := by
    intro c
    unfold ColumnMoveWeight SR
    rw [upperLeftEmbedSplit_glue Q h (by omega) U c, Matrix.mul_assoc, dif_pos hA0]
    exact point Q hAB hA0 hC' hη1 hη2 M₁ g₂ ξ ζ₁ ζ₂ c
  rw [integral_congr_ae (ae_of_all _ hG), splitQuotientMeasure_pi Q, integral_smul_nnreal_measure, integral_const_mul]
  have key := four_inv Q hC' (⟨Hf, partial_integral_mem_schwartzBruhat Q _ _ (g0_lc Q hC' hAB hη1 _ _ _ _ _) (g0_cs Q hAB hη2 M₁ g₂ _ _ _)⟩ :
    SchwartzBruhatSpace _ Q.w)
  dsimp only at key
  rw [key]
  have hY : ∀ (z : Fin r → Q.x.K) (w : Fin (n - j) → Q.x.K),
      (fun i => z i + (fun i : Fin r => -ξ i - (if i.val + 1 = j - 1 + r - n + 1 then 2 * Q.dv else 0)) i +
        2 * Q.dv * spl Q hAB (0, w) i) =
      (fun c : Fin r => z c - ξ c - (if c.val + 1 = j + r - n then 2 * Q.dv else 0) +
        (if hc : j + r - n ≤ c.val then 2 * Q.dv * w ⟨c.val - (j + r - n), by have := c.2; omega⟩ else 0)) := by
    intro z w; funext i
    simp only [spl]
    by_cases hi : i.val < j - 1 + r - n + 1
    · rw [dif_pos hi, dif_neg (by omega)]
      by_cases hi2 : i.val + 1 = j + r - n
      · rw [if_pos (by omega), if_pos hi2]; simp only [Pi.zero_apply, mul_zero, add_zero]; ring
      · rw [if_neg (by omega), if_neg hi2]; simp only [Pi.zero_apply, mul_zero, add_zero]; ring
    · rw [dif_neg hi, dif_pos (by omega), if_neg (by omega), if_neg (by omega)]
      have e : (⟨i.val - (j - 1 + r - n + 1), by have := i.2; omega⟩ : Fin (n - j)) =
          ⟨i.val - (j + r - n), by have := i.2; omega⟩ := Fin.ext (by simp only; omega)
      rw [e]; ring
  have hHf0 : Hf 0 = SL Q n r j η g₁.val g₂.val U ξ ζ₁ ζ₂ := by
    unfold SL
    refine integral_congr_ae (ae_of_all _ fun e => ?_)
    show h0 Q η M₁.val g₂.val ζ₁ ζ₂ (e.1, fun i => e.1 i +
      (fun i : Fin r => -ξ i - (if i.val + 1 = j - 1 + r - n + 1 then 2 * Q.dv else 0)) i +
        2 * Q.dv * spl Q hAB (0, e.2) i) = _
    rw [hY e.1 e.2]
    rfl
  rw [hHf0, NNReal.smul_def, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  have tp : 0 < ‖(2 : Q.x.K) * Q.dv‖ := norm_pos_iff.2 (ArtinGaloisProofs.a5x_xs2.tw_ne Q)
  have hA : ((j - 1 + r - n + 1 : ℕ) : ℝ) = ((j + r - n : ℕ) : ℝ) := by congr 1; omega
  rw [NNReal.coe_pow, Real.coe_toNNReal _ (Real.rpow_nonneg tp.le _), ← Real.rpow_natCast, ← Real.rpow_mul tp.le,
    ← Real.rpow_natCast _ r, ← Real.rpow_add tp, hA]
  congr 1
  push_cast
  ring

end ArtinGaloisProofs.a5x_four

theorem ArtinGalois.EllipticWhittakerLocal.xFour_holds : ArtinGalois.EllipticWhittakerLocal.XFour := ArtinGaloisProofs.a5x_four.four
