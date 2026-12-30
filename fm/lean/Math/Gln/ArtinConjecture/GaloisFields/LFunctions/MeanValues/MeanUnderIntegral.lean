import Gln.ArtinConjecture.GaloisFields.LFunctions.Insertion.Statement
import Gln.ArtinConjecture.GaloisFields.LFunctions.CoefficientwiseIntegrals.TruncatedData
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.CoefficientLength
import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightFamilies.ExponentialSelection
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.MeanCrossBound
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGaloisProofs.MeanCoefficientwiseIntegral

section coord
variable {X : Type} (V : Submodule ℂ (X → ℂ))

lemma coord_bound [Module.Finite ℂ V] (φ : Module.Dual ℂ V) :
    ∃ C, ∀ (f : V) (M : ℝ), (∀ x, ‖(f : X → ℂ) x‖ ≤ M) → ‖φ f‖ ≤ C * M := by
  let ev : X → Module.Dual ℂ V := fun x => (LinearMap.proj x).comp V.subtype
  have h : φ ∈ Submodule.span ℂ (Set.range ev) := by
    have : Submodule.span ℂ (Set.range ev) = ⊤ := Submodule.span_eq_top_of_ne_zero fun v hv => by
      by_contra hn
      push Not at hn
      refine hv ?_
      apply Subtype.ext
      funext x
      exact hn _ ⟨x, rfl⟩
    rw [this]; trivial
  induction h using Submodule.span_induction with
  | mem ψ hψ =>
    obtain ⟨x, rfl⟩ := hψ
    exact ⟨1, fun f M hM => by simpa [ev] using hM x⟩
  | zero => exact ⟨0, fun f M _ => by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨C, hC⟩ := ha
    obtain ⟨C', hC'⟩ := hb
    refine ⟨C + C', fun f M hM => ?_⟩
    rw [LinearMap.add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC f M hM) (hC' f M hM))
  | smul s a _ ha =>
    obtain ⟨C, hC⟩ := ha
    refine ⟨‖s‖ * C, fun f M hM => ?_⟩
    rw [LinearMap.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC f M hM) (norm_nonneg _)

end coord

variable {B : Base} {c : Consts} {W : TowerWithFamilies B}

lemma mean_bd (hM : MeanValueSeriesProperties.Mono) (hW : W.Ax c) (i : W.Fam) {l : ℝ} (hl : 1 ≤ l) (M R : ℝ) :
    ∃ C, ∀ᶠ t in atTop, ∀ f ∈ W.LenK i l, (∀ g, ‖f g‖ ≤ R) →
      ∀ b : B.P → ℂ, (∀ p, ‖b p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) → ‖W.meanTr i f t b‖ ≤ C := by
  have := hW.a3.prob
  have : IsProbabilityMeasure W.μK := by unfold TowerWithFamilies.μK; infer_instance
  have hB := hW.pl
  have := Module.Finite.iff_fg.2 (A6Poly.compactLengthSpace_fg W hM hB hW.a3 i l)
  let bs := Module.finBasis ℂ (W.LenK i l)
  obtain ⟨Cc, hCc⟩ := Classical.axiom_of_choice fun k => coord_bound (W.LenK i l) (bs.coord k)
  set ball := {b : B.P → ℂ | ∀ p, ‖b p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)}
  have hb : ∀ b ∈ ball, ∀ p, ‖b p‖ ≤ |M| := fun b hb p => (hb p).trans
    ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast placeNorm_pos_of_mono hM hB p)
        (by
          have : 0 < c.ϑ := by unfold Consts.ϑ; positivity
          linarith))))
  obtain ⟨K₀, hK₀⟩ := hW.a3.l32 M
  have one : ∀ k, ∃ C, ∀ᶠ t in atTop, ∀ b ∈ ball, ‖W.meanTr i (bs k : W.K → ℂ) t b‖ ≤ C := fun k => by
    set f : W.K → ℂ := (bs k : W.K → ℂ)
    have hU : TendstoUniformlyOn (fun t b => W.meanTr i f t b) (W.placewiseMean i f) atTop ball :=
      ((hK₀ i).2 l hl f (bs k).2).1
    obtain ⟨hfm, Mf, hMf⟩ := A6Poly.measurableBounded_of_mem_compactLengthSpace W i (bs k).2
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hU 1 one_pos)
    obtain ⟨K, hKb⟩ := exists_norm_expValue_trunc_le (P := B.toPlaces) hM hB t₀ |M| (W.N + 1)
    refine ⟨Mf * K + 2, eventually_atTop.2 ⟨t₀, fun t ht b hbb => ?_⟩⟩
    have h1 := dist_eq_norm (W.placewiseMean i f b) (W.meanTr i f t₀ b) ▸ ht₀ t₀ le_rfl b hbb
    have h2 := dist_eq_norm (W.placewiseMean i f b) (W.meanTr i f t b) ▸ ht₀ t ht b hbb
    have h3 : ‖W.meanTr i f t₀ b‖ ≤ Mf * K := by
      refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun g => ?_)).trans_eq
        (by rw [probReal_univ, mul_one])
      rw [norm_mul]
      exact mul_le_mul (hMf g) (hKb (fun p => W.x i p g) b (hb b hbb) fun p => A6Poly.x_norm W i p g)
        (norm_nonneg _) ((norm_nonneg _).trans (hMf g))
    have := norm_le_norm_add_norm_sub' (W.meanTr i f t b) (W.placewiseMean i f b)
    have := norm_le_norm_add_norm_sub' (W.placewiseMean i f b) (W.meanTr i f t₀ b)
    linarith [norm_sub_rev (W.meanTr i f t b) (W.placewiseMean i f b),
      norm_sub_rev (W.meanTr i f t₀ b) (W.placewiseMean i f b)]
  choose C hC using one
  refine ⟨∑ k, Cc k * R * C k, ?_⟩
  filter_upwards [eventually_all.2 hC] with t ht f hf hfR b hb'
  have e : f = ∑ k, bs.coord k ⟨f, hf⟩ • (bs k : W.K → ℂ) := by
    have := congrArg Subtype.val (bs.sum_repr ⟨f, hf⟩)
    rw [AddSubmonoidClass.coe_finsetSum] at this
    exact this.symm
  obtain ⟨K₂, hK₂⟩ := exists_norm_expValue_trunc_le (P := B.toPlaces) hM hB t |M| (W.N + 1)
  have hi : ∀ k, Integrable (fun g => bs.coord k ⟨f, hf⟩ •
      ((bs k : W.K → ℂ) g * W.NormalizedExponentialFunction i (part 0 t b) g)) W.μK := fun k => by
    obtain ⟨hfm, Mf, hMf⟩ := A6Poly.measurableBounded_of_mem_compactLengthSpace W i (bs k).2
    have h0 : Integrable ((bs k : W.K → ℂ) * fun g => PairingExponentialForm (fun p => W.x i p g) (tr t b)) W.μK := by
     refine (Integrable.of_bound (hfm.mul (measurable_expValue_trunc hM hB (U := W.K)
      (a := fun _ : W.K => b) (l := fun g p => W.x i p g) (fun p => measurable_const)
      (fun p => A6Poly.meas_x W i p) t)).aestronglyMeasurable (Mf * K₂) (Eventually.of_forall fun g => ?_))
     rw [Pi.mul_apply, norm_mul]
     exact mul_le_mul (hMf g) (hK₂ (fun p => W.x i p g) b (hb b hb') fun p => A6Poly.x_norm W i p g)
        (norm_nonneg _) ((norm_nonneg _).trans (hMf g))
    exact h0.smul (bs.coord k ⟨f, hf⟩)
  have : W.meanTr i f t b = ∑ k, bs.coord k ⟨f, hf⟩ * W.meanTr i (bs k : W.K → ℂ) t b := by
    simp only [TowerWithFamilies.meanTr, ← smul_eq_mul (α := ℂ) (bs.coord _ _), ← integral_smul]
    rw [← integral_finsetSum _ fun k _ => hi k]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    conv_lhs => rw [e]
    simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
  rw [this]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (hCc k ⟨f, hf⟩ R hfR) (ht k b hb') (norm_nonneg _)
    ((norm_nonneg _).trans (hCc k ⟨f, hf⟩ R hfR))

lemma mean_u (hM : MeanValueSeriesProperties.Mono) (hW : W.Ax c) (i : W.Fam) {U : Type} [MeasurableSpace U] (m : Measure U) [SigmaFinite m]
    {C : U → ℂ} (hC : Integrable C m) {a : U → B.P → ℂ} (ham : ∀ p, Measurable fun u => a u p)
    {a₀ Θ : B.P → ℂ} {l M : ℝ} (hl : 1 ≤ l) (hs : (Function.support a₀).Finite)
    (ha : ∀ u p, ‖a u p‖ ≤ ‖a₀ p‖) (ha₀ : ∀ p, ‖a₀ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2))
    (hΘ : ∀ p, ‖Θ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) {h : U → W.K → ℂ} (hh : ∀ u, h u ∈ W.LenK i l)
    (hm : Measurable fun x : U × W.K => h x.1 x.2) (hb : ∀ u g, ‖h u g‖ ≤ M) (k : ℂ) :
    W.placewiseMean i (fun g => k * ∫ u, C u * W.NormalizedExponentialFunction i (a u) g * h u g ∂m) Θ =
      k * ∫ u, C u * D (a u) Θ * W.placewiseMean i (h u) (Θ + a u) ∂m := by
  have := hW.a3.prob
  have : IsProbabilityMeasure W.μK := by unfold TowerWithFamilies.μK; infer_instance
  have hB := hW.pl
  have hx : ∀ p g, ‖W.x i p g‖ ≤ W.N + 1 := A6Poly.x_norm W i
  have hxm : ∀ p, Measurable (W.x i p) := A6Poly.meas_x W i
  set ball := {b : B.P → ℂ | ∀ p, ‖b p‖ ≤ (M + M) * (nm p : ℝ) ^ (-c.ϑ / 2)}
  have hmem : ∀ u, Θ + a u ∈ ball := fun u p => (norm_add_le _ _).trans
    ((add_le_add (hΘ p) ((ha u p).trans (ha₀ p))).trans_eq (add_mul M M _).symm)
  obtain ⟨K₀, hK₀⟩ := hW.a3.l32 (M + M)
  obtain ⟨Cb, hCb⟩ := mean_bd hM hW i hl (M + M) M
  have hB' : ∀ b : B.P → ℂ, (∀ p, ‖b p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) → ∀ p, ‖b p‖ ≤ |M| := fun b hb p => (hb p).trans
    ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast placeNorm_pos_of_mono hM hB p)
        (by
          have : 0 < c.ϑ := by unfold Consts.ϑ; positivity
          linarith))))
  let w : B.P → ℝ := fun p => ‖a₀ p‖ * ‖Θ (bar p)‖
  have hw : Summable w := summable_of_ne_finset_zero (s := hs.toFinset) fun p hp => by
    simp [w, show a₀ p = 0 by simpa using hp]
  have hwb : ∀ u p, ‖a u p * Θ (bar p)‖ ≤ w p := fun u p => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (ha u p) (norm_nonneg _)
  let H : ℕ → U → ℂ := fun t u => C u * D (tr t (a u)) (tr t Θ) * W.meanTr i (h u) t (Θ + a u)
  have hev : ∀ᶠ t : ℕ in atTop, AEStronglyMeasurable (H t) m ∧
      W.meanTr i (fun g => k * ∫ u, C u * W.NormalizedExponentialFunction i (a u) g * h u g ∂m) t Θ = k * ∫ u, H t u ∂m := by
    filter_upwards [eventually_ge_atTop (hs.toFinset.sup fun p => nm p)] with t ht
    have htr : ∀ u, tr t (a u) = a u := fun u => by
      funext p
      by_cases hp : a₀ p = 0
      · have : a u p = 0 := norm_le_zero_iff.1 ((ha u p).trans (by simp [hp]))
        by_cases hn : nm p ≤ t
        · rw [tr_in hM hB _ hn]
        · rw [tr_out _ hn, this]
      · exact tr_in hM hB _ ((Finset.le_sup (f := fun p => nm p) (by simpa using hp)).trans ht)
    obtain ⟨K₂, hK₂⟩ := exists_norm_expValue_trunc_le (P := B.toPlaces) hM hB t |M| (W.N + 1)
    let F : W.K → U → ℂ := fun g u =>
      PairingExponentialForm (fun p => W.x i p g) (tr t Θ) * (C u * (PairingExponentialForm (fun p => W.x i p g) (tr t (a u)) * h u g))
    have hFi : Integrable (Function.uncurry F) (W.μK.prod m) := by
      refine (((integrable_const K₂).mul_prod (hC.norm.mul_const (K₂ * M)))).mono' ?_
        (Eventually.of_forall fun z => ?_)
      · exact ((measurable_expValue_trunc hM hB (a := fun _ : W.K × U => Θ) (l := fun z : W.K × U => fun p => W.x i p z.1)
            (fun p => measurable_const) (fun p => (hxm p).comp measurable_fst) t)).aestronglyMeasurable.mul
          (hC.aestronglyMeasurable.comp_snd.mul ((measurable_expValue_trunc hM hB
            (a := fun z : W.K × U => a z.2) (l := fun z : W.K × U => fun p => W.x i p z.1)
            (fun p => (ham p).comp measurable_snd) (fun p => (hxm p).comp measurable_fst) t).mul
              (hm.comp (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable)
      · simp only [Function.uncurry, F, norm_mul]
        have k1 := hK₂ (fun p => W.x i p z.1) Θ (hB' Θ hΘ) fun p => hx p z.1
        have k2 := hK₂ (fun p => W.x i p z.1) (a z.2) (hB' _ fun p => (ha z.2 p).trans (ha₀ p)) fun p => hx p z.1
        have n0 : 0 ≤ K₂ := (norm_nonneg _).trans k1
        gcongr
        exact hb _ _
    have hFH : ∀ u, ∫ g, F g u ∂W.μK = H t u := fun u => by
      show _ = C u * D (tr t (a u)) (tr t Θ) * ∫ g, h u g * PairingExponentialForm (fun p => W.x i p g) (tr t (Θ + a u)) ∂W.μK
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      have := expValue_trunc_mul hM hB t (fun p => W.x i p g) (a u) Θ
      rw [add_comm (a u) Θ] at this
      simp only [F]
      linear_combination (C u * h u g) * this
    refine ⟨hFi.integral_prod_right.aestronglyMeasurable.congr (Eventually.of_forall hFH), ?_⟩
    calc W.meanTr i (fun g => k * ∫ u, C u * W.NormalizedExponentialFunction i (a u) g * h u g ∂m) t Θ
        = ∫ g, k * ∫ u, F g u ∂m ∂W.μK := integral_congr_ae (Eventually.of_forall fun g => by
          show (k * ∫ u, C u * W.NormalizedExponentialFunction i (a u) g * h u g ∂m) * PairingExponentialForm (fun p => W.x i p g) (tr t Θ) = _
          simp only [F, integral_const_mul, htr]
          rw [mul_assoc, mul_comm _ (PairingExponentialForm _ _)]
          congr 2
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          exact mul_assoc _ _ _)
      _ = k * ∫ u, ∫ g, F g u ∂W.μK ∂m := by rw [integral_const_mul, integral_integral_swap hFi]
      _ = k * ∫ u, H t u ∂m := congrArg (k * ·) (integral_congr_ae (Eventually.of_forall hFH))
  have hlim : ∀ u, Tendsto (fun t => H t u) atTop (𝓝 (C u * D (a u) Θ * W.placewiseMean i (h u) (Θ + a u))) :=
    fun u => ((D_tendsto hM hB hw (hwb u)).const_mul _).mul (((hK₀ i).2 l hl (h u) (hh u)).1.tendsto_at (hmem u))
  have hbound : ∀ᶠ t in atTop, ∀ᵐ u ∂m, ‖H t u‖ ≤ ‖C u‖ * Real.exp (∑' p, w p) * Cb := by
    filter_upwards [hCb] with t ht
    refine Eventually.of_forall fun u => ?_
    simp only [H, norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (D_norm _ _ hw (tr_w (hwb u) t)) (norm_nonneg _))
      (ht _ (hh u) (hb u) _ (hmem u)) (norm_nonneg _) (by positivity)
  apply Tendsto.limUnder_eq
  refine ((tendsto_integral_filter_of_dominated_convergence _ (hev.mono fun t ht => ht.1) hbound
    ((hC.norm.mul_const _).mul_const _) (Eventually.of_forall hlim)).const_mul k).congr' ?_
  filter_upwards [hev] with t ht using ht.2.symm

lemma integrable_cpow_mul_kk {Y x : ℝ} (hY : 0 < Y) (hx : 0 < x) :
    Integrable fun t : ℝ => (Y : ℂ) ^ ((x : ℂ) + t * I) * kk ((x : ℂ) + t * I) := by
  refine (WeightFamilyTotal.integrable_kk_line hx).bdd_mul (c := Y ^ x) (Continuous.const_cpow (by fun_prop)
    (Or.inl (by exact_mod_cast hY.ne'))).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]
  simp

end ArtinGaloisProofs.MeanCrossBound
