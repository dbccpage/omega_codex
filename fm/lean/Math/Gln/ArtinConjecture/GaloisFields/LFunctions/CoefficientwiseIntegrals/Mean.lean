import Gln.ArtinConjecture.GaloisFields.LFunctions.CoefficientwiseIntegrals.Product
import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValues.MeanHolomorphy
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.MeanCoefficientwiseIntegral
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.CoefficientwiseIntegralClaims

set_option maxHeartbeats 800000 in
theorem mean_int {B : Base} {c : Consts} (W : TowerWithFamilies B) (hT : MeanValueTheory.BasicEstimatesConjunction) (hB : B.toPlaces.HasBoundedNormMultiplicity)
    (hA : W.A3 c) (i : W.Fam) {U : Type} [MeasurableSpace U] (m : Measure U) [SigmaFinite m]
    {G : U → ℂ} {a : U → B.P → ℂ} {Θ : B.P → ℂ} {w : B.P → ℝ} {L M l : ℝ} (hl : 1 ≤ l)
    (hf : Fam m G a L) (hab : ∀ u p, ‖a u p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2))
    (hΘ : ∀ p, ‖Θ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) (hw : Summable w)
    (h : ∀ u p, ‖a u p * Θ (bar p)‖ ≤ w p) {f : W.K → ℂ} (hfl : f ∈ W.LenK i l) :
    Integrable (fun u => G u * D (a u) Θ * W.placewiseMean i f (Θ + a u)) m ∧
    W.placewiseMean i (f * coefficientwiseIntegral (QuadraticExpSeries fun p g => W.x i p g) m G a) Θ =
      ∫ u, G u * D (a u) Θ * W.placewiseMean i f (Θ + a u) ∂m := by
  obtain ⟨⟨hM, hX, hPol, -⟩, hE, -⟩ := hT
  obtain ⟨hprob, hP⟩ := hPol B c W hB hA
  have := hprob
  obtain ⟨-, -, hx, hK, -⟩ := hP i
  obtain ⟨hfm, ⟨Mf, hMf⟩, -⟩ := hK l f hfl
  have hxm := fun p => A6Mean.x_meas W i p
  set ball := {b : B.P → ℂ | ∀ p, ‖b p‖ ≤ (M + M) * (nm p : ℝ) ^ (-c.ϑ / 2)}
  have hmem : ∀ u, Θ + a u ∈ ball := fun u p => (norm_add_le _ _).trans
    ((add_le_add (hΘ p) (hab u p)).trans_eq (add_mul M M _).symm)
  obtain ⟨K₀, hK₀⟩ := hA.l32 (M + M)
  have hU : TendstoUniformlyOn (fun t b => W.meanTr i f t b) (W.placewiseMean i f) atTop ball :=
    ((hK₀ i).2 l hl f hfl).1
  have hbd : ∀ b ∈ ball, ∀ p, ‖b p‖ ≤ |M + M| := fun b hb p => (hb p).trans
    ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast placeNorm_pos_of_mono hM hB p)
        (by
          have : 0 < c.ϑ := by unfold Consts.ϑ; positivity
          linarith))))
  obtain ⟨C, hC⟩ : ∃ C, ∀ᶠ t in atTop, ∀ b ∈ ball, ‖W.meanTr i f t b‖ ≤ C := by
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hU 1 one_pos)
    obtain ⟨K, hKb⟩ := exists_norm_expValue_trunc_le (P := B.toPlaces) hM hB t₀ |M + M| (W.N + 1)
    refine ⟨Mf * K + 2, eventually_atTop.2 ⟨t₀, fun t ht b hb => ?_⟩⟩
    have h1 := dist_eq_norm (W.placewiseMean i f b) (W.meanTr i f t₀ b) ▸ ht₀ t₀ le_rfl b hb
    have h2 := dist_eq_norm (W.placewiseMean i f b) (W.meanTr i f t b) ▸ ht₀ t ht b hb
    have h3 : ‖W.meanTr i f t₀ b‖ ≤ Mf * K := by
      refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun g => ?_)).trans_eq
        (by rw [probReal_univ, mul_one])
      rw [norm_mul]
      exact mul_le_mul (hMf g) (hKb (fun p => W.x i p g) b (hbd b hb) fun p => (hx p g).2)
        (norm_nonneg _) ((norm_nonneg _).trans (hMf g))
    have := norm_le_norm_add_norm_sub' (W.meanTr i f t b) (W.placewiseMean i f b)
    have := norm_le_norm_add_norm_sub' (W.placewiseMean i f b) (W.meanTr i f t₀ b)
    linarith [norm_sub_rev (W.meanTr i f t b) (W.placewiseMean i f b),
      norm_sub_rev (W.meanTr i f t₀ b) (W.placewiseMean i f b)]
  obtain ⟨hG, ha, ⟨Ma, hMa⟩, -⟩ := id hf
  let H : ℕ → U → ℂ := fun t u => G u * D (tr t (a u)) (tr t Θ) * W.meanTr i f t (Θ + a u)
  have hev : ∀ᶠ t : ℕ in atTop, AEStronglyMeasurable (H t) m ∧
      W.meanTr i (f * coefficientwiseIntegral (QuadraticExpSeries fun p g => W.x i p g) m G a) t Θ = ∫ u, H t u ∂m := by
    filter_upwards [eventually_ge_atTop ⌈L⌉₊] with t ht
    have htL : L ≤ (t : ℝ) := (Nat.le_ceil L).trans (by exact_mod_cast ht)
    obtain ⟨K₁, hK₁⟩ := exists_norm_expValue_trunc_le (P := B.toPlaces) hM hB t Ma (W.N + 1)
    obtain ⟨K₂, hK₂⟩ := exists_norm_expValue_trunc_le (P := B.toPlaces) hM hB t (|M + M| + |M|) (W.N + 1)
    have hΘb : ∀ p, ‖Θ p‖ ≤ |M + M| + |M| := fun p => (hΘ p).trans
      (((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
          (by exact_mod_cast placeNorm_pos_of_mono hM hB p)
          (by
            have : 0 < c.ϑ := by unfold Consts.ϑ; positivity
            linarith)))).trans (le_add_of_nonneg_left (abs_nonneg _)))
    let F : W.K → U → ℂ := fun g u =>
      f g * PairingExponentialForm (fun p => W.x i p g) (tr t Θ) * (G u * PairingExponentialForm (fun p => W.x i p g) (tr t (a u)))
    have hFi : Integrable (Function.uncurry F) (W.μK.prod m) := by
      refine (((integrable_const (Mf * K₂ : ℝ)).mul_prod (hG.norm.mul_const K₁))).mono' ?_
        (Eventually.of_forall fun z => ?_)
      · exact ((hfm.comp measurable_fst).mul (measurable_expValue_trunc hM hB
            (a := fun _ : W.K × U => Θ) (l := fun z : W.K × U => fun p => W.x i p z.1)
            (fun p => measurable_const) (fun p => (hxm p).comp measurable_fst) t)).aestronglyMeasurable.mul
          (hG.aestronglyMeasurable.comp_snd.mul (measurable_expValue_trunc hM hB
            (a := fun z : W.K × U => a z.2) (l := fun z : W.K × U => fun p => W.x i p z.1)
            (fun p => (ha p).comp measurable_snd) (fun p => (hxm p).comp measurable_fst) t).aestronglyMeasurable)
      · simp only [Function.uncurry, F, norm_mul]
        have n0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf z.1)
        have n2 : 0 ≤ K₂ := (norm_nonneg _).trans (hK₂ (fun p => W.x i p z.1) Θ hΘb fun p => (hx p z.1).2)
        refine mul_le_mul (mul_le_mul (hMf _) (hK₂ _ Θ hΘb fun p => (hx p z.1).2) (norm_nonneg _) n0) ?_
          (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (hK₁ _ _ (hMa z.2) fun p => (hx p z.1).2) (norm_nonneg _)
    have hFH : ∀ u, ∫ g, F g u ∂W.μK = H t u := fun u => by
      show _ = G u * D (tr t (a u)) (tr t Θ) * ∫ g, f g * PairingExponentialForm (fun p => W.x i p g) (tr t (Θ + a u)) ∂W.μK
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      have := expValue_trunc_mul hM hB t (fun p => W.x i p g) (a u) Θ
      rw [add_comm (a u) Θ] at this
      simp only [F]
      linear_combination (f g * G u) * this
    refine ⟨hFi.integral_prod_right.aestronglyMeasurable.congr (Eventually.of_forall hFH), ?_⟩
    calc W.meanTr i (f * coefficientwiseIntegral (QuadraticExpSeries fun p g => W.x i p g) m G a) t Θ
        = ∫ g, ∫ u, F g u ∂m ∂W.μK := integral_congr_ae (Eventually.of_forall fun g => by
          show f g * coefficientwiseIntegral (QuadraticExpSeries fun p g => W.x i p g) m G a g * PairingExponentialForm (fun p => W.x i p g) (tr t Θ) = _
          simp only [F, seriesIntegral_quadraticExpSeries hM hX hE hB hf htL (fun p g => W.x i p g) g, integral_const_mul]
          ring)
      _ = ∫ u, ∫ g, F g u ∂W.μK ∂m := integral_integral_swap hFi
      _ = ∫ u, H t u ∂m := integral_congr_ae (Eventually.of_forall hFH)
  have hlim : ∀ u, Tendsto (fun t => H t u) atTop (𝓝 (G u * D (a u) Θ * W.placewiseMean i f (Θ + a u))) :=
    fun u => ((D_tendsto hM hB hw (h u)).const_mul _).mul (hU.tendsto_at (hmem u))
  have hbound : ∀ᶠ t in atTop, ∀ᵐ u ∂m, ‖H t u‖ ≤ ‖G u‖ * Real.exp (∑' p, w p) * C := by
    filter_upwards [hC] with t ht
    refine Eventually.of_forall fun u => ?_
    simp only [H, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (D_norm _ _ hw (tr_w (h u) t)) (norm_nonneg _))
      (ht _ (hmem u)) (norm_nonneg _) (by positivity)
  have hmeas : ∀ᶠ t in atTop, AEStronglyMeasurable (H t) m := hev.mono fun t ht => ht.1
  have hgi : Integrable (fun u => ‖G u‖ * Real.exp (∑' p, w p) * C) m :=
    (hG.norm.mul_const _).mul_const _
  refine ⟨?_, ?_⟩
  · obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 hmeas
    refine hgi.mono' (aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => ht₀ (n + t₀) (Nat.le_add_left _ _))
      (Eventually.of_forall fun u => (hlim u).comp (tendsto_add_atTop_nat t₀)))
      (Eventually.of_forall fun u => ?_)
    refine le_of_tendsto (hlim u).norm ?_
    filter_upwards [hC] with t ht
    simp only [H, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (D_norm _ _ hw (tr_w (h u) t)) (norm_nonneg _))
      (ht _ (hmem u)) (norm_nonneg _) (by positivity)
  · apply Tendsto.limUnder_eq
    refine (tendsto_integral_filter_of_dominated_convergence _ hmeas hbound hgi
      (Eventually.of_forall hlim)).congr' ?_
    filter_upwards [hev] with t ht using ht.2.symm

end ArtinGaloisProofs.MeanCoefficientwiseIntegral

namespace ArtinGalois.CoefficientwiseIntegralClaims
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGaloisProofs.MeanCoefficientwiseIntegral

theorem prodIntN_holds : ProdIntN := by
  intro hT P hP X U U' _ _ m m' _ _ l G G' a a' w L L' hL hL' hf hf' hw h
  exact prod_int hT.1.1 hT.1.2.1 hT.2.1 hP l hL hL' hf hf' hw h

theorem meanIntN_holds : MeanIntN := by
  intro hT B c W hB hA i U _ m G a Θ w L M l hl hf _ hab hΘ hw h f hfl
  have hfin := (memLp_one_iff_integrable.2 hf.1).aefinStronglyMeasurable one_ne_zero ENNReal.one_ne_top
  set S := hfin.sigmaFiniteSet with hS
  have hz := hfin.ae_eq_zero_compl
  have hSm : MeasurableSet S := hfin.measurableSet
  have hres : ∀ φ : U → ℂ, ∫ u, G u * φ u ∂m.restrict S = ∫ u, G u * φ u ∂m := fun φ => by
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    filter_upwards [(ae_restrict_iff' hSm.compl).1 hz] with u hu hu'
    rw [hu hu']
    simp
  have hf' : Fam (m.restrict S) G a L :=
    ⟨hf.1.restrict, hf.2.1, hf.2.2.1, fun μ hμ => (hres _).trans (hf.2.2.2 μ hμ)⟩
  obtain ⟨h1, h2⟩ := mean_int W hT hB hA i (m.restrict S) hl hf' hab hΘ hw h hfl
  have hi : coefficientwiseIntegral (QuadraticExpSeries fun p g => W.x i p g) (m.restrict S) G a =
      coefficientwiseIntegral (QuadraticExpSeries fun p g => W.x i p g) m G a := by simp only [coefficientwiseIntegral, hres]
  rw [hi] at h2
  constructor
  · refine IntegrableOn.integrable_of_ae_notMem_eq_zero (s := S) h1 ?_
    filter_upwards [(ae_restrict_iff' hSm.compl).1 hz] with u hu hu'
    rw [hu hu']
    simp
  · rw [h2]
    simp only [mul_assoc]
    exact hres fun u => D (a u) Θ * W.placewiseMean i f (Θ + a u)

end ArtinGalois.CoefficientwiseIntegralClaims
