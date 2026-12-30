import Gln.ArtinConjecture.GaloisFields.LFunctions.CoefficientwiseIntegrals.TruncatedData
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.MeanCoefficientwiseIntegral
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.CoefficientwiseIntegralClaims

variable {P : Places} {U U' : Type} [MeasurableSpace U] [MeasurableSpace U'] {m : Measure U}
  {m' : Measure U'} {G : U → ℂ} {G' : U' → ℂ} {a : U → P.P → ℂ} {a' : U' → P.P → ℂ} {L L' : ℝ}
  {w : P.P → ℝ}

theorem mono_int {G : U → ℂ} (hG : Integrable G m) (ha : ∀ p, Measurable fun u => a u p) {M : ℝ}
    (hb : ∀ u p, ‖a u p‖ ≤ M) (μ : P.P →₀ ℕ) : Integrable (fun u => G u * mono (a u) μ) m :=
  hG.mul_bdd (mono_meas ha μ).aestronglyMeasurable (Eventually.of_forall fun u => mono_norm_le (hb u) μ)

set_option maxHeartbeats 800000 in
theorem integrable_prod_mul_crossFactor (hM : MeanValueSeriesProperties.Mono) (hP : P.HasBoundedNormMultiplicity) [SigmaFinite m] [SigmaFinite m'] (hf : Fam m G a L)
    (hf' : Fam m' G' a' L') (hw : Summable w) (h : ∀ u u' p, ‖a u p * a' u' (bar p)‖ ≤ w p) :
    Integrable (fun t => G t.1 * G' t.2 * D (a t.1) (a' t.2)) (m.prod m') :=
  (hf.1.mul_prod hf'.1).mul_bdd
    (D_meas' hM hP hw (a := fun t : U × U' => a t.1) (a' := fun t : U × U' => a' t.2)
      (fun t => h t.1 t.2) (fun p => (hf.2.1 p).comp measurable_fst)
      (fun p => (hf'.2.1 p).comp measurable_snd)).aestronglyMeasurable
    (Eventually.of_forall fun t => D_norm _ _ hw (h t.1 t.2))

theorem vanish0 (hM : MeanValueSeriesProperties.Mono) (hP : P.HasBoundedNormMultiplicity) [SigmaFinite m] [SigmaFinite m'] (hL : 0 ≤ L)
    (hf : Fam m G a L) (hf' : Fam m' G' a' L') (hw : Summable w)
    (h : ∀ u u' p, ‖a u p * a' u' (bar p)‖ ≤ w p)
    (κ κ' : P.P →₀ ℕ) (hk : L * L' < (len κ : ℝ) * len κ') :
    ∫ t, G t.1 * G' t.2 * D (a t.1) (a' t.2) * mono (a t.1) κ * mono (a' t.2) κ' ∂m.prod m' = 0 := by
  have := countable hM hP
  obtain ⟨hG, ha, ⟨M, hb⟩, hv⟩ := hf
  obtain ⟨hG', ha', ⟨M', hb'⟩, hv'⟩ := hf'
  obtain ⟨hbar, -, -, hlen, -, -, -, hexp⟩ := hM P hP
  have hinj : Function.Injective (bar : P.P → P.P) := fun p q e => by
    rw [← (hbar p).1, ← (hbar q).1, e]
  let l : U × U' → P.P → ℂ := fun t p => a t.1 p * a' t.2 (bar p)
  let G₂ : U × U' → ℂ := fun t => G t.1 * mono (a t.1) κ * (G' t.2 * mono (a' t.2) κ')
  have hG₂ : Integrable G₂ (m.prod m') := (mono_int hG ha hb κ).mul_prod (mono_int hG' ha' hb' κ')
  let F : (P.P →₀ ℕ) → U × U' → ℂ := fun ν t => G₂ t * (mono (l t) ν / (fact ν : ℂ))
  let b : (P.P →₀ ℕ) → ℝ := fun ν => ‖mono (fun p => (w p : ℂ)) ν‖ / (fact ν : ℝ)
  have hlb : ∀ t ν, ‖mono (l t) ν / (fact ν : ℂ)‖ ≤ b ν := fun t ν => by
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (mono_norm_le (h t.1 t.2) ν) (Nat.cast_nonneg _)
  have hl : ∀ p, Measurable fun t => l t p := fun p =>
    ((ha p).comp measurable_fst).mul ((ha' _).comp measurable_snd)
  have hFi : ∀ ν, Integrable (F ν) (m.prod m') := fun ν =>
    hG₂.mul_bdd ((mono_meas hl ν).div_const _).aestronglyMeasurable (Eventually.of_forall fun t => hlb t ν)
  have hs : Summable fun ν => ∫ t, ‖F ν t‖ ∂m.prod m' :=
    Summable.of_nonneg_of_le (fun ν => integral_nonneg fun t => norm_nonneg _)
      (fun ν => (integral_mono (hFi ν).norm (hG₂.norm.mul_const (b ν)) fun t => by
        simp only [F, norm_mul]
        exact mul_le_mul_of_nonneg_left (hlb t ν) (norm_nonneg _)).trans_eq (integral_mul_const _ _))
      ((hexp _ (by simpa [Complex.norm_real] using hw.norm)).2.summable.mul_left _)
  have h1 := hasSum_integral_of_summable_integral_norm hFi hs
  have h2 : ∫ t, ∑' ν, F ν t ∂m.prod m' =
      ∫ t, G t.1 * G' t.2 * D (a t.1) (a' t.2) * mono (a t.1) κ * mono (a' t.2) κ' ∂m.prod m' := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [F]
    rw [tsum_mul_left,
      (hexp (l t) (Summable.of_nonneg_of_le (fun p => norm_nonneg _) (h t.1 t.2) hw)).1.tsum_eq]
    simp only [G₂, D, pr, l]
    ring
  rw [← h2, ← h1.tsum_eq]
  refine (tsum_congr fun ν => ?_).trans tsum_zero
  have e : ∀ t, F ν t = G t.1 * mono (a t.1) (κ + ν) *
      (G' t.2 * mono (a' t.2) (κ' + ν.mapDomain bar)) / (fact ν : ℂ) := fun t => by
    rw [(hlen κ ν).2.2, (hlen κ' _).2.2]
    have : mono (l t) ν = mono (a t.1) ν * mono (a' t.2) (ν.mapDomain bar) := by
      simp only [mono]
      rw [Finsupp.prod_mapDomain_index_inj hinj, ← Finsupp.prod_mul]
      exact Finsupp.prod_congr fun p _ => mul_pow _ _ _
    simp only [F, G₂, this]
    ring
  simp only [e]
  rw [integral_div, integral_prod_mul (fun u => G u * mono (a u) (κ + ν))
    (fun u => G' u * mono (a' u) (κ' + ν.mapDomain bar))]
  by_cases hc : L < len (κ + ν)
  · simp [hv _ hc]
  · rw [hv' _ ?_]
    · simp
    by_contra hc'
    rw [not_lt] at hc hc'
    have h3 : (len κ : ℝ) ≤ len (κ + ν) := by
      rw [(hlen κ ν).1, Nat.cast_mul]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast (hlen ν ν).2.1)
    have h4 : (len κ' : ℝ) ≤ len (κ' + ν.mapDomain bar) := by
      rw [(hlen κ' _).1, Nat.cast_mul]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast (hlen (ν.mapDomain bar) ν).2.1)
    exact hk.not_ge (mul_le_mul (h3.trans hc) (h4.trans hc') (Nat.cast_nonneg _) hL)

theorem vanish (hM : MeanValueSeriesProperties.Mono) (hP : P.HasBoundedNormMultiplicity) [SigmaFinite m] [SigmaFinite m'] (hL : 0 ≤ L)
    (hf : Fam m G a L) (hf' : Fam m' G' a' L') (hw : Summable w)
    (h : ∀ u u' p, ‖a u p * a' u' (bar p)‖ ≤ w p)
    (μ : P.P →₀ ℕ) (hμ : L * L' < len μ) :
    ∫ t, G t.1 * G' t.2 * D (a t.1) (a' t.2) * mono (a t.1 + a' t.2) μ ∂m.prod m' = 0 := by
  obtain ⟨-, -, -, hlen, -⟩ := hM P hP
  obtain ⟨M, hb⟩ := hf.2.2.1
  obtain ⟨M', hb'⟩ := hf'.2.2.1
  let Q : (P.P →₀ ℕ) → Prop := fun μ => ∀ κ κ', L * L' < (len κ : ℝ) * len κ' * len μ →
    ∫ t, G t.1 * G' t.2 * D (a t.1) (a' t.2) * mono (a t.1) κ * mono (a' t.2) κ' *
      mono (a t.1 + a' t.2) μ ∂m.prod m' = 0
  have h0 : ∀ c : P.P → ℂ, mono c 0 = 1 := fun c => by simp [mono]
  have l0 : (len (0 : P.P →₀ ℕ) : ℝ) = 1 := by simp [len]
  have hstep : ∀ p μ, Q μ → Q (μ + Finsupp.single p 1) := by
    intro p μ hQ κ κ' hk
    have hI : ∀ κ κ', Integrable (fun t : U × U' => G t.1 * G' t.2 * D (a t.1) (a' t.2) *
        mono (a t.1) κ * mono (a' t.2) κ' * mono (a t.1 + a' t.2) μ) (m.prod m') := fun κ κ' =>
      mono_int (mono_int (mono_int (integrable_prod_mul_crossFactor hM hP hf hf' hw h)
        (fun p => (hf.2.1 p).comp measurable_fst) (fun t => hb t.1) κ)
        (fun p => (hf'.2.1 p).comp measurable_snd) (fun t => hb' t.2) κ')
        (fun p => ((hf.2.1 p).comp measurable_fst).add ((hf'.2.1 p).comp measurable_snd))
        (fun t p => (norm_add_le _ _).trans (add_le_add (hb t.1 p) (hb' t.2 p))) μ
    rw [(hlen μ _).1, Nat.cast_mul] at hk
    have z1 := hQ (κ + Finsupp.single p 1) κ' (by rw [(hlen κ _).1, Nat.cast_mul]; linarith)
    have z2 := hQ κ (κ' + Finsupp.single p 1) (by rw [(hlen κ' _).1, Nat.cast_mul]; linarith)
    refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans
      ((integral_add (hI (κ + Finsupp.single p 1) κ') (hI κ (κ' + Finsupp.single p 1))).trans
        (by rw [z1, z2, add_zero]))
    have e1 : ∀ c : P.P → ℂ, mono c (Finsupp.single p 1) = c p := fun c => by
      simp [mono, Finsupp.prod_single_index]
    simp only [(hlen κ (Finsupp.single p 1)).2.2, (hlen κ' (Finsupp.single p 1)).2.2,
      (hlen μ (Finsupp.single p 1)).2.2, e1, Pi.add_apply]
    ring
  have hall : ∀ μ, Q μ := by
    intro μ
    induction μ using Finsupp.induction with
    | zero =>
      intro κ κ' hk
      simp only [h0, mul_one]
      exact vanish0 hM hP hL hf hf' hw h κ κ' (by simpa [l0] using hk)
    | single_add p k f _ hk0 ih =>
      clear hμ hk0
      induction k with
      | zero => simpa using ih
      | succ k ih' =>
        rw [Finsupp.single_add, add_right_comm]
        exact hstep p _ ih'
  simpa [h0] using hall μ 0 0 (by simpa [l0] using hμ)

set_option maxHeartbeats 800000 in
theorem prod_int (hM : MeanValueSeriesProperties.Mono) (hX : MeanValueSeriesProperties.FormalExponentialProperties) (hE : LabelledConfigurationBounds.ExponentialFiniteSumIdentity) (hP : P.HasBoundedNormMultiplicity) [SigmaFinite m]
    [SigmaFinite m'] {X : Type} (l : P.P → X → ℂ) (hL : 1 ≤ L) (hL' : 1 ≤ L') (hf : Fam m G a L)
    (hf' : Fam m' G' a' L') (hw : Summable w) (h : ∀ u u' p, ‖a u p * a' u' (bar p)‖ ≤ w p) :
    Fam (m.prod m') (fun t => G t.1 * G' t.2 * D (a t.1) (a' t.2)) (fun t => a t.1 + a' t.2) (L * L') ∧
    coefficientwiseIntegral (QuadraticExpSeries l) m G a * coefficientwiseIntegral (QuadraticExpSeries l) m' G' a' =
      coefficientwiseIntegral (QuadraticExpSeries l) (m.prod m') (fun t => G t.1 * G' t.2 * D (a t.1) (a' t.2))
        fun t => a t.1 + a' t.2 := by
  have hL0 : 0 ≤ L := by linarith
  obtain ⟨M, hb⟩ := hf.2.2.1
  obtain ⟨M', hb'⟩ := hf'.2.2.1
  have hsm : ∀ p, Measurable fun t : U × U' => a t.1 p + a' t.2 p := fun p =>
    ((hf.2.1 p).comp measurable_fst).add ((hf'.2.1 p).comp measurable_snd)
  have hF : Fam (m.prod m') (fun t => G t.1 * G' t.2 * D (a t.1) (a' t.2))
      (fun t => a t.1 + a' t.2) (L * L') :=
    ⟨integrable_prod_mul_crossFactor hM hP hf hf' hw h, hsm,
      ⟨M + M', fun t p => (norm_add_le _ _).trans (add_le_add (hb t.1 p) (hb' t.2 p))⟩,
      fun μ hμ => vanish hM hP hL0 hf hf' hw h μ hμ⟩
  refine ⟨hF, funext fun x => ?_⟩
  set S := ((hM P hP).2.1 (L * L')).2.toFinset with hS
  let Gt : ℕ → U × U' → ℂ := fun T t => G t.1 * G' t.2 * D (tr T (a t.1)) (tr T (a' t.2))
  have hev : ∀ T : ℕ, L * L' ≤ T → coefficientwiseIntegral (QuadraticExpSeries l) m G a x * coefficientwiseIntegral (QuadraticExpSeries l) m' G' a' x =
      ∑ μ ∈ S, (∫ t, Gt T t * mono (tr T (a t.1 + a' t.2)) μ ∂m.prod m') *
        MvPowerSeries.coeff μ (QuadraticExpSeries l) x := by
    intro T hT
    have hTL : L ≤ T := (le_mul_of_one_le_right hL0 hL').trans hT
    have hTL' : L' ≤ T := (le_mul_of_one_le_left (by linarith) hL).trans hT
    have fa := fam_tr hM hP hf hTL
    have fa' := fam_tr hM hP hf' hTL'
    have hw' : ∀ u u' p, ‖tr T (a u) p * tr T (a' u') (bar p)‖ ≤ w p := fun u u' => tr_w (h u u') T
    have hv : ∀ μ, L * L' < len μ →
        ∫ t, Gt T t * mono (tr T (a t.1 + a' t.2)) μ ∂m.prod m' = 0 := fun μ hμ => by
      simp only [Gt, tr_add]
      exact vanish hM hP hL0 fa fa' hw hw' μ hμ
    have fT : Fam (m.prod m') (Gt T) (fun t => tr T (a t.1 + a' t.2)) (L * L') :=
      ⟨integrable_prod_mul_crossFactor (a := fun u => tr T (a u)) (a' := fun u => tr T (a' u)) hM hP fa fa' hw hw',
        tr_meas (a := fun t : U × U' => a t.1 + a' t.2) hsm T,
        ⟨M + M', fun t p => (tr_le (a := a t.1 + a' t.2) p).trans
          ((norm_add_le _ _).trans (add_le_add (hb t.1 p) (hb' t.2 p)))⟩,
        hv⟩
    rw [← seriesIntegral_eq_sum_coeff hM hP (QuadraticExpSeries l) hv x, seriesIntegral_quadraticExpSeries hM hX hE hP fT hT l x,
      seriesIntegral_quadraticExpSeries hM hX hE hP hf hTL l x, seriesIntegral_quadraticExpSeries hM hX hE hP hf' hTL' l x, ← integral_prod_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [Gt, tr_tr]
    linear_combination (G t.1 * G' t.2) * expValue_trunc_mul hM hP T (fun p => l p x) (a t.1) (a' t.2)
  rw [Pi.mul_apply, seriesIntegral_eq_sum_coeff hM hP (QuadraticExpSeries l) hF.2.2.2 x, ← hS]
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
    (tendsto_finset_sum S fun μ _ => Tendsto.mul_const _ (?_ : Tendsto
      (fun T => ∫ t, Gt T t * mono (tr T (a t.1 + a' t.2)) μ ∂m.prod m') atTop _))
  · filter_upwards [eventually_ge_atTop ⌈L * L'⌉₊] with T hT
    exact hev T ((Nat.le_ceil _).trans (by exact_mod_cast hT))
  · refine tendsto_integral_of_dominated_convergence
      (fun t => ‖G t.1 * G' t.2‖ * Real.exp (∑' p, w p) * ‖mono (fun _ : P.P => ((M + M' : ℝ) : ℂ)) μ‖)
      (fun T => ?_) (((hf.1.mul_prod hf'.1).norm.mul_const _).mul_const _) (fun T => ?_) ?_
    · exact ((hf.1.mul_prod hf'.1).aestronglyMeasurable.mul (D_meas hM hP
        (fun p => (hf.2.1 p).comp measurable_fst) (fun p => (hf'.2.1 p).comp measurable_snd)
          T).aestronglyMeasurable).mul (mono_meas (tr_meas (a := fun t : U × U' => a t.1 + a' t.2) hsm T) μ).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ?_
      simp only [Gt]
      rw [norm_mul, norm_mul (G t.1 * G' t.2)]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (D_norm _ _ hw (tr_w (h t.1 t.2) T)) (norm_nonneg _))
        (mono_norm_le (fun p => (tr_le (a := a t.1 + a' t.2) p).trans ((norm_add_le _ _).trans (add_le_add (hb t.1 p) (hb' t.2 p)))) μ)
        (norm_nonneg _) (by positivity)
    · refine Eventually.of_forall fun t => Tendsto.mul ((D_tendsto hM hP hw (h t.1 t.2)).const_mul _) ?_
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [eventually_ge_atTop (μ.support.sup nm)] with T hT
      exact Finset.prod_congr rfl fun p hp => by
        simp only [tr_in hM hP _ ((Finset.le_sup (f := nm) hp).trans hT)]

end ArtinGaloisProofs.MeanCoefficientwiseIntegral
