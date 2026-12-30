import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergSmoothing.ColumnIteration
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergSmoothing.InverseTranspose
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergSmoothing.IteratedColumnAverage
import Gln.ArtinConjecture.GaloisFields.LFunctions.LatticeAverages.WhittakerModelStable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.ColumnSmoothingIdentity
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.WhittakerUnipotentIntegral₂ ArtinGaloisProofs.a5x_iter ArtinGaloisProofs.LocalRankinSelbergIntegrals
variable {x : LocalCorrespondence.LF} {n m : ℕ}

theorem whittakerUnipotentIntegral_change_of_variables (D : LocalCorrespondence.Ms x) (hmn : m < n) (F : x.G n → ℂ) (h : x.G m) :
    (∫ u : Fin (n - m - 1) × Fin m → x.K, LocalCorrespondence.ev F (LocalCorrespondence.blk n h u) ∂Measure.pi fun _ => D.dx) =
      ((‖h.val.det‖ : ℝ) : ℂ) ^ (n - m - 1) * WhittakerUnipotentIntegral D n m (n - 1) (fun g => LocalCorrespondence.ev F (g.val * upperLeftBlockEmbed n h.val)) := by
  rw [whittakerUnipotentIntegral_eq_integral_lowerBlock (l := n - m - 1) D _ (by omega)]
  have e1 : ∀ X : Fin (n - m - 1) × Fin m → x.K, (fun g : x.G n => LocalCorrespondence.ev F (g.val * upperLeftBlockEmbed n h.val)) (LowerBlockUnipotent₅ n X) =
      LocalCorrespondence.ev F (upperLeftBlockEmbed n h.val + LowerBlockMatrix₃ n (fun p => ((fun c => X (p.1, c)) ᵥ* h.val) p.2)) := fun X => by
    show LocalCorrespondence.ev F ((LowerBlockUnipotent₅ n X).val * upperLeftBlockEmbed n h.val) = _
    rw [Lu_val_eq_one_add_Mm, add_mul, one_mul, Mm_mul_ulG_eq_vecMul (by omega)]
  simp only [e1]
  rw [row_integral D h (fun u => LocalCorrespondence.ev F (upperLeftBlockEmbed n h.val + LowerBlockMatrix₃ n u))]
  have e2 : ∀ u : Fin (n - m - 1) × Fin m → x.K, LocalCorrespondence.ev F (LocalCorrespondence.blk n h u) = LocalCorrespondence.ev F (upperLeftBlockEmbed n h.val + LowerBlockMatrix₃ n u) :=
    fun u => by rw [blk_eq]
  simp only [e2]
  have ht : ((‖h.val.det‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.2 (Matrix.GeneralLinearGroup.det_ne_zero h)
  push_cast
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht), one_mul]

theorem zero_blk (D : LocalCorrespondence.Ms x) (F : x.G n → ℂ) (h : x.G m) :
    (∫ u : Fin 0 × Fin m → x.K, LocalCorrespondence.ev F (LocalCorrespondence.blk n h u) ∂Measure.pi fun _ => D.dx) = LocalCorrespondence.ev F (upperLeftBlockEmbed n h.val) := by
  simp only [blk_eq, Mm_of_empty_rows, add_zero]
  exact int_empty D _

theorem whittakerUnipotentIntegral_self_eq₂ (D : LocalCorrespondence.Ms x) (F : x.G n → ℂ) (h : x.G m) :
    WhittakerUnipotentIntegral D n m m (fun g => LocalCorrespondence.ev F (g.val * upperLeftBlockEmbed n h.val)) = LocalCorrespondence.ev F (upperLeftBlockEmbed n h.val) := by
  rw [whittakerUnipotentIntegral_eq_integral_lowerBlock (l := 0) D _ (by omega)]
  have e : ∀ X : Fin 0 × Fin m → x.K, (fun g : x.G n => LocalCorrespondence.ev F (g.val * upperLeftBlockEmbed n h.val)) (LowerBlockUnipotent₅ n X) =
      LocalCorrespondence.ev F (upperLeftBlockEmbed n h.val) := fun X => by
    show LocalCorrespondence.ev F ((LowerBlockUnipotent₅ n X).val * upperLeftBlockEmbed n h.val) = _
    rw [Lu_val_eq_one_add_Mm, Mm_of_empty_rows, add_zero, one_mul]
  simp only [e]
  exact int_empty D _

theorem column_smoothing_identity (hA : WhittakerOrbitalStep) : BoxSmoothingDualZetaIdentity := by
  intro x D n m σ τ hm hmn hσ hτ V hV W' hW'
  refine ⟨0, fun l₀ => ?_⟩
  obtain ⟨hmem, V₀, hV₀, hinv⟩ := wt_mem D hmn σ hV
  have hwh : WhittakerAverageMemModel := by have := ArtinGalois.EllipticWhittakerLocal.whittakerAverageMemModelClaim_holds; unfold ArtinGalois.EllipticWhittakerLocal.WhittakerAverageMemModelClaim at this; exact this
  obtain ⟨L₀, hL⟩ := whittakerUnipotentIntegral_iterate_columns hA hwh x (InverseCharacterMeasureDatum D) n m hmn V₀ hV₀
  let lv : ℕ → ℕ := fun i => (i + 1) * (L₀ + l₀)
  have hcont : Continuous (LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde V)) := (good_of_mem hmem).cont
  have hstep : ∀ i, lv i + L₀ ≤ lv (i + 1) := fun i => by
    show (i + 1) * (L₀ + l₀) + L₀ ≤ (i + 1 + 1) * (L₀ + l₀)
    have e : (i + 1 + 1) * (L₀ + l₀) = (i + 1) * (L₀ + l₀) + (L₀ + l₀) := by ring
    omega
  have key := hL (tIrr σ) _ hmem hinv lv (by show L₀ ≤ (0 + 1) * (L₀ + l₀); omega) hstep
  refine ⟨fun i => lv (Fin.rev i).val, fun i => ?_, fun s _ => ?_⟩
  · show l₀ ≤ ((Fin.rev i).val + 1) * (L₀ + l₀)
    nlinarith
  · have inner : ∀ h : x.G m,
        (∫ u : Fin (n - m - 1) × Fin m → x.K,
          LocalCorrespondence.ev (LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde (boxSmoothing D n m (fun i => lv (Fin.rev i).val) V))) (LocalCorrespondence.blk n h u)
            ∂Measure.pi fun _ => D.dx) =
        ∫ u : Fin 0 × Fin m → x.K, LocalCorrespondence.ev (LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde V)) (LocalCorrespondence.blk n h u) ∂Measure.pi fun _ => D.dx := by
      intro h
      rw [show LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde (boxSmoothing D n m (fun i => lv (Fin.rev i).val) V)) =
          iteratedColumnAverage D n m lv (LocalCorrespondence.partialLongWeylTranslate m (LocalCorrespondence.tilde V)) from funext (smooth_eq D hmn lv V hcont),
        whittakerUnipotentIntegral_change_of_variables D hmn, zero_blk D, ← whittakerUnipotentIntegral_self_eq₂ D]
      exact (key h).symm
    unfold LocalCorrespondence.RankinSelbergIntegralLowerRank
    simp only [inner]

end ArtinGaloisProofs.ColumnSmoothingIdentity

theorem ArtinGalois.EllipticWhittakerLocal.boxSmoothingDualOfWhittakerStep_holds : ArtinGalois.EllipticWhittakerLocal.BoxSmoothingDualOfWhittakerStep := by
  unfold ArtinGalois.EllipticWhittakerLocal.BoxSmoothingDualOfWhittakerStep
  exact ArtinGaloisProofs.ColumnSmoothingIdentity.column_smoothing_identity
