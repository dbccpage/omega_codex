import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.EulerProductMeans.PlacesOfBoundedNorm
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.FactorizationOverPlaces
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

theorem ucs_tendsto {α : Type*} (F : ℕ → α → ℂ) (s : Set α) (h : UniformCauchySeqOn F atTop s) :
    TendstoUniformlyOn F (fun a => limUnder atTop fun t => F t a) atTop s :=
  h.tendstoUniformlyOn_of_tendsto fun a ha =>
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (h.cauchySeq ha))

variable {B : Base} (W : TowerWithFamilies B)

theorem lt_q_of_notMem_boundedPlaces (hAx : B.toPlaces.HasBoundedNormMultiplicity) (t : ℝ) (v : B.V) (hv : v ∉ PlacesOfNormLe₂ hAx t) : t < B.q v := by
  by_contra h
  rw [not_lt] at h
  apply hv
  have hp : (⟨(v, false, 1), fun h => absurd h Bool.false_ne_true⟩ : B.P) ∈ {p : B.P | (nm p : ℝ) ≤ t} := by
    change ((B.q v ^ 1 : ℕ) : ℝ) ≤ t
    rw [pow_one]; exact h
  exact place_mem_boundedPlaces_of_norm_le hAx t _ hp

theorem mean_one [∀ v, IsProbabilityMeasure (W.hμ v)] (hAx : B.toPlaces.HasBoundedNormMultiplicity) (s : Set (B.P → ℂ)) (i : W.Fam)
    (ε : B.V → ℝ) (hε0 : ∀ v, 0 ≤ ε v) (hεs : Summable ε)
    (hb : ∀ t : ℕ, ∀ v, ∀ a ∈ s, ‖∫ h, LocalGroupFactor W i v (part 0 t a) h ∂W.hμ v - 1‖ ≤ ε v)
    (hU : ∀ v, UniformCauchySeqOn (fun (t : ℕ) a => ∫ h, LocalGroupFactor W i v (part 0 t a) h ∂W.hμ v) atTop s) :
    TendstoUniformlyOn (fun t a => W.meanTr i 1 t a) (W.placewiseMean i 1) atTop s ∧
      ∀ a ∈ s, ‖W.placewiseMean i 1 a‖ ≤ Real.exp (∑' v, ε v) := by
  have hC : UniformCauchySeqOn (fun t a => W.meanTr i 1 t a) atTop s := by
    have := unif_prod (fun (t : ℕ) v a => ∫ h, LocalGroupFactor W i v (part 0 t a) h ∂W.hμ v) _ s ε hε0 hεs hb
      (fun v => ucs_tendsto _ s (hU v)) (fun t => PlacesOfNormLe₂ hAx t)
      (fun t v hv a _ => localGroupFactor_far W i v a t (lt_q_of_notMem_boundedPlaces hAx t v hv))
    simpa only [meanTr_one W hAx] using this
  have hT := ucs_tendsto _ s hC
  refine ⟨hT, fun a ha => ?_⟩
  have hlim : Tendsto (fun t => W.meanTr i 1 t a) atTop (𝓝 (W.placewiseMean i 1 a)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hC.cauchySeq ha))
  refine le_of_tendsto hlim.norm (Eventually.of_forall fun t => ?_)
  rw [meanTr_one W hAx]
  exact norm_prod_le_exp ε hε0 hεs _ _ fun v _ => hb t v a ha

end ArtinGaloisProofs.FactorizationOverPlaces
