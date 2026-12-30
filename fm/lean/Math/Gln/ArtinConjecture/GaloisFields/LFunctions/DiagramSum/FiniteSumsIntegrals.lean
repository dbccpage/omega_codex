import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramSum.LineWeight
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ExpansionCollapse
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
open ArtinGaloisProofs.LoneResidue (wg integrable_lineWeight)

theorem sum_through {Θ T K D : Type} [MeasurableSpace Θ] [MeasurableSpace T] {μ : Measure Θ}
    {ν : K → Measure T} [∀ k, IsFiniteMeasure (ν k)] {w : Θ → ℂ} {wb : Θ → ℝ} (hwb : Integrable wb μ)
    (hwm : Measurable w) (hw : ∀ θ, ‖w θ‖ ≤ wb θ) (Ks : Finset K) (Ds : Finset D) (F : D → K → Θ → T → ℂ)
    (hm : ∀ d ∈ Ds, ∀ κ ∈ Ks, Measurable (fun z : Θ × T => F d κ z.1 z.2))
    (hb : ∀ d ∈ Ds, ∀ κ ∈ Ks, ∃ C, ∀ θ, ∀ᵐ t ∂(ν κ), ‖F d κ θ t‖ ≤ C) :
    ∑ d ∈ Ds, ∫ θ, w θ * ∑ κ ∈ Ks, ∫ t, F d κ θ t ∂(ν κ) ∂μ =
      ∫ θ, w θ * ∑ κ ∈ Ks, ∫ t, ∑ d ∈ Ds, F d κ θ t ∂(ν κ) ∂μ := by
  have hit : ∀ d ∈ Ds, ∀ κ ∈ Ks, ∀ θ, Integrable (fun t => F d κ θ t) (ν κ) := fun d hd κ hκ θ => by
    obtain ⟨C, hC⟩ := hb d hd κ hκ
    exact Integrable.of_bound ((hm d hd κ hκ).comp measurable_prodMk_left).aestronglyMeasurable C (hC θ)
  have hiθ : ∀ d ∈ Ds, Integrable (fun θ => w θ * ∑ κ ∈ Ks, ∫ t, F d κ θ t ∂(ν κ)) μ := fun d hd => by
    choose C hC using hb d hd
    have hmeas : ∀ κ ∈ Ks, Measurable (fun θ => ∫ t, F d κ θ t ∂(ν κ)) :=
      fun κ hκ => ((hm d hd κ hκ).stronglyMeasurable.integral_prod_right' (ν := ν κ)).measurable
    refine Integrable.mono' (hwb.mul_const (∑ κ ∈ Ks.attach, |C κ.1 κ.2| * (ν κ.1).real Set.univ)) ?_ ?_
    · exact (hwm.mul (Finset.measurable_fun_sum _ fun κ hκ => hmeas κ hκ)).aestronglyMeasurable
    · filter_upwards with θ
      rw [norm_mul]
      refine mul_le_mul (hw θ) ((norm_sum_le _ _).trans ?_) (norm_nonneg _) ((norm_nonneg _).trans (hw θ))
      rw [← Finset.sum_attach Ks]
      exact Finset.sum_le_sum fun κ _ =>
        norm_integral_le_of_norm_le_const ((hC κ.1 κ.2 θ).mono fun t ht => ht.trans (le_abs_self _))
  rw [← integral_finsetSum _ fun d hd => hiθ d hd]
  congr 1; funext θ
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun κ hκ => (integral_finsetSum _ fun d hd => hit d hd κ hκ θ).symm

end ArtinGaloisProofs.ExpansionCollapse
