import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.UnipotentTranslation
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnipotentUnfolding.IwasawaHaarMeasure
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.UnipotentQuotientIntegralNonneg

theorem int_nonneg {α : Type} [MeasurableSpace α] (μ : Measure α) (f : α → ℂ) (h : ∀ a, 0 ≤ f a) :
    0 ≤ ∫ a, f a ∂μ := by
  have e : f = fun a => (((f a).re : ℝ) : ℂ) := funext fun a =>
    Complex.ext (by simp) (by simpa using ((Complex.le_def.1 (h a)).2).symm)
  rw [e, integral_complex_ofReal]
  exact Complex.zero_le_real.2 (integral_nonneg fun a => (Complex.le_def.1 (h a)).1)

theorem unipotentQuotientIntegral_nonneg {x : LocalCorrespondence.LF} {m : ℕ} (D : LocalCorrespondence.Ms x) (F : x.G m → ℂ) (h : ∀ g, 0 ≤ F g) :
    0 ≤ LocalCorrespondence.iwasawaIntegral₂ D F := by
  unfold LocalCorrespondence.iwasawaIntegral₂
  refine tsum_nonneg fun a => mul_nonneg ?_ (int_nonneg _ _ fun k => ?_)
  · refine Finset.prod_nonneg fun i _ => ?_
    rw [show ((x.q : ℂ)) ^ ((↑m - 1 - 2 * ↑↑i) * a i) = (((x.q : ℝ) ^ ((↑m - 1 - 2 * ↑↑i) * a i) : ℝ) : ℂ) by
      push_cast; rfl]
    exact Complex.zero_le_real.2 (zpow_nonneg (Nat.cast_nonneg _) _)
  · unfold LocalCorrespondence.ev; split_ifs
    · exact h _
    · exact le_rfl

end ArtinGaloisProofs.UnipotentQuotientIntegralNonneg
