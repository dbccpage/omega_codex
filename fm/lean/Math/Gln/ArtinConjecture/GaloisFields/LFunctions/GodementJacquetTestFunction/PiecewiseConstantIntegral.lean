import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquetTestFunction.DiagonalEmbedding
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GodementJacquetBox

theorem sum_int {G : Type} [MeasurableSpace G] (μ : Measure G) (X : ℤ → Set G) (hd : Pairwise (Function.onFun Disjoint X))
    (hm : ∀ k, MeasurableSet (X k)) (hf : ∀ k, μ (X k) < ⊤) (F : G → ℂ) (f : ℤ → ℂ)
    (h1 : ∀ k, ∀ g ∈ X k, F g = f k) (h0 : ∀ g, (∀ k, g ∉ X k) → F g = 0) :
    ∫ g, F g ∂μ = ∑' k, μ.real (X k) * f k := by
  have exists_opens_agree_mem : ∀ k, ∫ g in X k, F g ∂μ = μ.real (X k) * f k := fun k => by
    rw [setIntegral_congr_fun (hm k) (fun g hg => h1 k g hg), setIntegral_const, Complex.real_smul]
  have hon : ∀ k, IntegrableOn F (X k) μ := fun k => by
    refine (integrableOn_congr_fun (fun g hg => (h1 k g hg).symm) (hm k)).1 ?_
    exact integrableOn_const (hf k).ne
  have hsupp : ∀ g, g ∉ ⋃ k, X k → F g = 0 := fun g hg => h0 g fun k hk => hg (Set.mem_iUnion.2 ⟨k, hk⟩)
  by_cases hF : Integrable F μ
  · have e1 : ∫ g, F g ∂μ = ∫ g in ⋃ k, X k, F g ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp).symm
    rw [e1, ← (hasSum_integral_iUnion hm hd hF.integrableOn).tsum_eq]
    exact tsum_congr exists_opens_agree_mem
  · rw [integral_undef hF]
    refine (tsum_eq_zero_of_not_summable fun hs => hF ?_).symm
    have hn : Summable fun k => ∫ g in X k, ‖F g‖ ∂μ := by
      refine (summable_norm_iff.2 hs).congr fun k => ?_
      rw [setIntegral_congr_fun (hm k) (fun g hg => by rw [h1 k g hg]), setIntegral_const, smul_eq_mul,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg]
    have hU := integrableOn_iUnion_of_summable_integral_norm hon hn
    exact (integrableOn_iff_integrable_of_support_subset fun g hg => by
      by_contra h; exact hg (hsupp g h)).1 hU

end ArtinGaloisProofs.GodementJacquetBox
