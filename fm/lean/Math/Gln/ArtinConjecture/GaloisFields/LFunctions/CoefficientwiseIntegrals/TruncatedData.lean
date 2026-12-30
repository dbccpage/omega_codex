import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.CoefficientwiseIntegrals
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.MeanCoefficientwiseIntegral
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.CoefficientwiseIntegralClaims

variable {P : Places}

def tr (t : ℕ) (a : P.P → ℂ) : P.P → ℂ := part 0 (t : ℝ) a

def PairingExponentialForm (l a : P.P → ℂ) : ℂ := exp (∑' p, a p * l p - pr a a / 2)

theorem placeNorm_pos_of_mono (hM : MeanValueSeriesProperties.Mono) (hP : P.HasBoundedNormMultiplicity) (p : P.P) : 0 < nm p := by
  have := ((hM P hP).1 p).2.2.2
  omega

theorem tr_le {t : ℕ} {a : P.P → ℂ} (p : P.P) : ‖tr t a p‖ ≤ ‖a p‖ := by
  simp only [tr, part]; split_ifs <;> simp

theorem tr_in (hM : MeanValueSeriesProperties.Mono) (hP : P.HasBoundedNormMultiplicity) {t : ℕ} (a : P.P → ℂ) {p : P.P} (h : nm p ≤ t) :
    tr t a p = a p := by
  simp only [tr, part]
  rw [if_pos]
  exact ⟨by exact_mod_cast placeNorm_pos_of_mono hM hP p, by exact_mod_cast h⟩

theorem tr_out {t : ℕ} (a : P.P → ℂ) {p : P.P} (h : ¬ nm p ≤ t) : tr t a p = 0 := by
  simp only [tr, part]
  rw [if_neg]
  exact fun hh => h (by exact_mod_cast hh.2)

theorem tr_add (t : ℕ) (a a' : P.P → ℂ) : tr t (a + a') = tr t a + tr t a' := by
  funext p; simp only [tr, part, Pi.add_apply]; split_ifs <;> simp

theorem tr_tr (t : ℕ) (a : P.P → ℂ) : tr t (tr t a) = tr t a := by
  funext p; simp only [tr, part]; split_ifs <;> rfl

theorem tr_fin (hM : MeanValueSeriesProperties.Mono) (hP : P.HasBoundedNormMultiplicity) (t : ℕ) :
    ∃ F : Finset P.P, (∀ p, p ∈ F ↔ nm p ≤ t) ∧ ∀ (a : P.P → ℂ) p, p ∉ F → tr t a p = 0 :=
  ⟨((hM P hP).2.1 t).1.toFinset, fun p => by simp, fun a p h => tr_out a (by simpa using h)⟩

theorem tr_support (hM : MeanValueSeriesProperties.Mono) (hP : P.HasBoundedNormMultiplicity) (t : ℕ) (a : P.P → ℂ) :
    (Function.support (tr t a)).Finite := by
  obtain ⟨F, -, hF⟩ := tr_fin hM hP t
  refine F.finite_toSet.subset fun p hp => ?_
  by_contra h
  exact hp (hF a p h)

theorem placeNorm_bar (hM : MeanValueSeriesProperties.Mono) (hP : P.HasBoundedNormMultiplicity) (p : P.P) : nm (bar p) = nm p := ((hM P hP).1 p).2.1

theorem pairing_trunc_trunc_eq_sum (hM : MeanValueSeriesProperties.Mono) (hP : P.HasBoundedNormMultiplicity) (t : ℕ) {F : Finset P.P} (hF : ∀ p, p ∈ F ↔ nm p ≤ t)
    (a b : P.P → ℂ) : pr (tr t a) (tr t b) = ∑ p ∈ F, a p * b (bar p) := by
  rw [pr, tsum_eq_sum (s := F) fun p h => by rw [tr_out a (fun hh => h ((hF p).2 hh)), zero_mul]]
  exact Finset.sum_congr rfl fun p h => by
    rw [tr_in hM hP a ((hF p).1 h), tr_in hM hP b (by rw [placeNorm_bar hM hP]; exact (hF p).1 h)]

theorem expValue_trunc_mul (hM : MeanValueSeriesProperties.Mono) (hP : P.HasBoundedNormMultiplicity) (t : ℕ) (l a b : P.P → ℂ) :
    PairingExponentialForm l (tr t a) * PairingExponentialForm l (tr t b) = D (tr t a) (tr t b) * PairingExponentialForm l (tr t (a + b)) := by
  obtain ⟨F, hF, hF0⟩ := tr_fin hM hP t
  have hs : ∀ c : P.P → ℂ, ∑' p, tr t c p * l p = ∑ p ∈ F, c p * l p := fun c => by
    rw [tsum_eq_sum (s := F) fun p h => by simp [hF0 c p h]]
    exact Finset.sum_congr rfl fun p h => by rw [tr_in hM hP c ((hF p).1 h)]
  have hc : pr (tr t b) (tr t a) = pr (tr t a) (tr t b) := (hM P hP).2.2.2.2.2.1 _ _
  rw [pairing_trunc_trunc_eq_sum hM hP t hF, pairing_trunc_trunc_eq_sum hM hP t hF] at hc
  simp only [PairingExponentialForm, D, ← exp_add, hs, pairing_trunc_trunc_eq_sum hM hP t hF, Pi.add_apply, add_mul, mul_add,
    Finset.sum_add_distrib, hc]
  congr 1
  ring

theorem mono_norm_le {a : P.P → ℂ} {M : P.P → ℝ} (h : ∀ p, ‖a p‖ ≤ M p) (μ : P.P →₀ ℕ) :
    ‖mono a μ‖ ≤ ‖mono (fun p => (M p : ℂ)) μ‖ := by
  simp only [mono, Finsupp.prod, norm_prod, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact Finset.prod_le_prod₀ (fun p _ => by positivity)
    fun p _ => pow_le_pow_left₀ (norm_nonneg _) ((h p).trans (le_abs_self _)) _

theorem mono_meas {U : Type} [MeasurableSpace U] {a : U → P.P → ℂ}
    (h : ∀ p, Measurable fun u => a u p) (μ : P.P →₀ ℕ) : Measurable fun u => mono (a u) μ := by
  simp only [mono, Finsupp.prod]
  exact Finset.measurable_prod _ fun p _ => (h p).pow_const _

theorem tr_meas {U : Type} [MeasurableSpace U] {a : U → P.P → ℂ}
    (h : ∀ p, Measurable fun u => a u p) (t : ℕ) (p : P.P) : Measurable fun u => tr t (a u) p := by
  simp only [tr, part]; split_ifs
  · exact h p
  · exact measurable_const

theorem placeNorm_le_length_of_mono (hM : MeanValueSeriesProperties.Mono) (hP : P.HasBoundedNormMultiplicity) {μ : P.P →₀ ℕ} {p : P.P} (h : p ∈ μ.support) :
    nm p ≤ len μ :=
  (Nat.le_self_pow (Finsupp.mem_support_iff.1 h) _).trans
    (Finset.single_le_prod' (f := fun q => nm q ^ μ q)
      (fun q _ => Nat.one_le_pow _ _ (placeNorm_pos_of_mono hM hP q)) h)

theorem coef_tr (hM : MeanValueSeriesProperties.Mono) (hP : P.HasBoundedNormMultiplicity) {U : Type} [MeasurableSpace U] {m : Measure U}
    {G : U → ℂ} {a : U → P.P → ℂ} {L : ℝ} (hf : Fam m G a L) {t : ℕ} (ht : L ≤ t) (μ : P.P →₀ ℕ) :
    ∫ u, G u * mono (tr t (a u)) μ ∂m = ∫ u, G u * mono (a u) μ ∂m := by
  by_cases h : ∀ p ∈ μ.support, nm p ≤ t
  · refine integral_congr_ae (Eventually.of_forall fun u => congrArg (G u * ·) ?_)
    exact Finset.prod_congr rfl fun p hp => by simp only [tr_in hM hP _ (h p hp)]
  · push Not at h
    obtain ⟨p, hp, hpt⟩ := h
    rw [hf.2.2.2 μ (ht.trans_lt (by exact_mod_cast hpt.trans_le (placeNorm_le_length_of_mono hM hP hp)))]
    have : ∀ u, mono (tr t (a u)) μ = 0 := fun u => Finset.prod_eq_zero hp (by
      simp only
      rw [tr_out _ (not_le.2 hpt), zero_pow (Finsupp.mem_support_iff.1 hp)])
    simp [this]

theorem fam_tr (hM : MeanValueSeriesProperties.Mono) (hP : P.HasBoundedNormMultiplicity) {U : Type} [MeasurableSpace U] {m : Measure U}
    {G : U → ℂ} {a : U → P.P → ℂ} {L : ℝ} (hf : Fam m G a L) {t : ℕ} (ht : L ≤ t) :
    Fam m G (fun u => tr t (a u)) L :=
  ⟨hf.1, tr_meas hf.2.1 t, hf.2.2.1.imp fun M h u p => (tr_le p).trans (h u p),
    fun μ hμ => (coef_tr hM hP hf ht μ).trans (hf.2.2.2 μ hμ)⟩

theorem countable (hM : MeanValueSeriesProperties.Mono) (hP : P.HasBoundedNormMultiplicity) : Countable (P.P →₀ ℕ) :=
  Set.countable_univ_iff.1 ((Set.countable_iUnion fun n : ℕ => ((hM P hP).2.1 n).2.countable).mono
    fun μ _ => Set.mem_iUnion.2 ⟨len μ, le_refl (len μ : ℝ)⟩)

theorem seriesIntegral_eq_sum_coeff (hM : MeanValueSeriesProperties.Mono) (hP : P.HasBoundedNormMultiplicity) {X U : Type} [MeasurableSpace U] {m : Measure U}
    {G : U → ℂ} {a : U → P.P → ℂ} {L : ℝ} (Φ : MvPowerSeries P.P (X → ℂ))
    (hv : ∀ μ, L < len μ → ∫ u, G u * mono (a u) μ ∂m = 0) (x : X) :
    coefficientwiseIntegral Φ m G a x = ∑ μ ∈ ((hM P hP).2.1 L).2.toFinset,
      (∫ u, G u * mono (a u) μ ∂m) * MvPowerSeries.coeff μ Φ x := by
  rw [coefficientwiseIntegral, finsum_eq_sum_of_support_subset (s := ((hM P hP).2.1 L).2.toFinset) _ ?_, Finset.sum_apply]
  · rfl
  · intro μ hμ
    rw [Set.Finite.coe_toFinset]
    by_contra h
    exact hμ (by simp [hv μ (not_le.1 h)])

theorem seriesIntegral_quadraticExpSeries (hM : MeanValueSeriesProperties.Mono) (hX : MeanValueSeriesProperties.FormalExponentialProperties) (hE : LabelledConfigurationBounds.ExponentialFiniteSumIdentity) (hP : P.HasBoundedNormMultiplicity) {X U : Type}
    [MeasurableSpace U] {m : Measure U} {G : U → ℂ} {a : U → P.P → ℂ} {L : ℝ} (hf : Fam m G a L)
    {t : ℕ} (ht : L ≤ t) (l : P.P → X → ℂ) (x : X) :
    coefficientwiseIntegral (QuadraticExpSeries l) m G a x = ∫ u, G u * PairingExponentialForm (fun p => l p x) (tr t (a u)) ∂m := by
  have := countable hM hP
  obtain ⟨hG, ha, ⟨M, hb⟩, hv⟩ := hf
  set lx := fun p => l p x
  have hb' : ∀ u p, ‖tr t (a u) p‖ ≤ ‖tr t (fun _ => (M : ℂ)) p‖ := fun u p => by
    by_cases h : nm p ≤ t
    · rw [tr_in hM hP _ h, tr_in hM hP _ h, Complex.norm_real]
      exact (hb u p).trans (le_abs_self _)
    · simp [tr_out _ h]
  let F : (P.P →₀ ℕ) → U → ℂ := fun μ u =>
    G u * (mono (tr t (a u)) μ * MvPowerSeries.coeff μ (QuadraticExpSeries lx))
  let b : (P.P →₀ ℕ) → ℝ := fun μ =>
    ‖mono (tr t (fun _ => (M : ℂ))) μ * MvPowerSeries.coeff μ (QuadraticExpSeries lx)‖
  have hFb : ∀ μ u, ‖F μ u‖ ≤ ‖G u‖ * b μ := fun μ u => by
    have : ‖mono (tr t (a u)) μ‖ ≤ ‖mono (tr t (fun _ => (M : ℂ))) μ‖ := by
      simp only [mono, Finsupp.prod, norm_prod, norm_pow]
      exact Finset.prod_le_prod₀ (fun p _ => by positivity)
        fun p _ => pow_le_pow_left₀ (norm_nonneg _) (hb' u p) _
    simp only [F, b, norm_mul]
    gcongr
  have hFi : ∀ μ, Integrable (F μ) m := fun μ => (hG.norm.mul_const (b μ)).mono'
    (hG.aestronglyMeasurable.mul ((mono_meas (tr_meas ha t) μ).mul_const _).aestronglyMeasurable)
    (Eventually.of_forall (hFb μ))
  have hs : Summable fun μ => ∫ u, ‖F μ u‖ ∂m :=
    Summable.of_nonneg_of_le (fun μ => integral_nonneg fun u => norm_nonneg _)
      (fun μ => (integral_mono (hFi μ).norm (hG.norm.mul_const (b μ)) (hFb μ)).trans_eq
        (integral_mul_const _ _))
      ((hE P hP lx _ (tr_support hM hP t _)).2.mul_left _)
  have h1 := hasSum_integral_of_summable_integral_norm hFi hs
  have h2 : ∫ u, ∑' μ, F μ u ∂m = ∫ u, G u * PairingExponentialForm lx (tr t (a u)) ∂m := by
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [F, PairingExponentialForm]
    rw [tsum_mul_left, (hE P hP lx _ (tr_support hM hP t _)).1.tsum_eq]
  rw [h2] at h1
  rw [← h1.tsum_eq, seriesIntegral_eq_sum_coeff hM hP (QuadraticExpSeries l) hv x]
  have hc : ∀ μ, ∫ u, F μ u ∂m =
      (∫ u, G u * mono (a u) μ ∂m) * MvPowerSeries.coeff μ (QuadraticExpSeries l) x := fun μ => by
    rw [← coef_tr hM hP ⟨hG, ha, ⟨M, hb⟩, hv⟩ ht μ, (hX P (X → ℂ)).2.2.2.2 X l μ x,
      ← integral_mul_const]
    simp only [F, lx, mul_assoc]
  rw [tsum_congr hc, tsum_eq_sum (s := ((hM P hP).2.1 L).2.toFinset) fun μ hμ => by
    rw [hv μ (not_le.1 (by simpa using hμ)), zero_mul]]

theorem D_norm (a a' : P.P → ℂ) {w : P.P → ℝ} (hw : Summable w)
    (h : ∀ p, ‖a p * a' (bar p)‖ ≤ w p) : ‖D a a'‖ ≤ Real.exp (∑' p, w p) := by
  rw [D, Complex.norm_exp, Real.exp_le_exp]
  exact (Complex.re_le_norm _).trans (tsum_of_norm_bounded hw.hasSum h)

theorem tr_w {a a' : P.P → ℂ} {w : P.P → ℝ} (h : ∀ p, ‖a p * a' (bar p)‖ ≤ w p) (t : ℕ) (p : P.P) :
    ‖tr t a p * tr t a' (bar p)‖ ≤ w p := by
  refine le_trans ?_ (h p)
  rw [norm_mul, norm_mul]
  exact mul_le_mul (tr_le p) (tr_le _) (norm_nonneg _) (norm_nonneg _)

theorem D_tendsto (hM : MeanValueSeriesProperties.Mono) (hP : P.HasBoundedNormMultiplicity) {a a' : P.P → ℂ} {w : P.P → ℝ} (hw : Summable w)
    (h : ∀ p, ‖a p * a' (bar p)‖ ≤ w p) :
    Tendsto (fun t => D (tr t a) (tr t a')) atTop (𝓝 (D a a')) := by
  refine (Complex.continuous_exp.tendsto _).comp
    (tendsto_tsum_of_dominated_convergence hw (fun p => ?_) (Eventually.of_forall fun t => tr_w h t))
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [eventually_ge_atTop (nm p)] with t ht
  rw [tr_in hM hP a ht, tr_in hM hP a' (by rw [placeNorm_bar hM hP]; exact ht)]

theorem D_meas (hM : MeanValueSeriesProperties.Mono) (hP : P.HasBoundedNormMultiplicity) {U : Type} [MeasurableSpace U] {a a' : U → P.P → ℂ}
    (ha : ∀ p, Measurable fun u => a u p) (ha' : ∀ p, Measurable fun u => a' u p) (t : ℕ) :
    Measurable fun u => D (tr t (a u)) (tr t (a' u)) := by
  obtain ⟨F, hF, -⟩ := tr_fin hM hP t
  simp only [D, pairing_trunc_trunc_eq_sum hM hP t hF]
  exact Complex.measurable_exp.comp (Finset.measurable_sum _ fun p _ => (ha p).mul (ha' _))

theorem D_meas' (hM : MeanValueSeriesProperties.Mono) (hP : P.HasBoundedNormMultiplicity) {U : Type} [MeasurableSpace U] {a a' : U → P.P → ℂ}
    {w : P.P → ℝ} (hw : Summable w) (h : ∀ u p, ‖a u p * a' u (bar p)‖ ≤ w p)
    (ha : ∀ p, Measurable fun u => a u p) (ha' : ∀ p, Measurable fun u => a' u p) :
    Measurable fun u => D (a u) (a' u) :=
  measurable_of_tendsto_metrizable (fun t => D_meas hM hP ha ha' t)
    (tendsto_pi_nhds.2 fun u => D_tendsto hM hP hw (h u))

theorem measurable_expValue_trunc (hM : MeanValueSeriesProperties.Mono) (hP : P.HasBoundedNormMultiplicity) {U : Type} [MeasurableSpace U] {a l : U → P.P → ℂ}
    (ha : ∀ p, Measurable fun u => a u p) (hl : ∀ p, Measurable fun u => l u p) (t : ℕ) :
    Measurable fun u => PairingExponentialForm (l u) (tr t (a u)) := by
  obtain ⟨F, hF, hF0⟩ := tr_fin hM hP t
  have hs : ∀ u, ∑' p, tr t (a u) p * l u p = ∑ p ∈ F, a u p * l u p := fun u => by
    rw [tsum_eq_sum (s := F) fun p h => by simp [hF0 (a u) p h]]
    exact Finset.sum_congr rfl fun p h => by rw [tr_in hM hP _ ((hF p).1 h)]
  simp only [PairingExponentialForm, hs, pairing_trunc_trunc_eq_sum hM hP t hF]
  exact Complex.measurable_exp.comp ((Finset.measurable_sum _ fun p _ => (ha p).mul (hl p)).sub
    ((Finset.measurable_sum _ fun p _ => (ha p).mul (ha _)).div_const _))

theorem exists_norm_expValue_trunc_le (hM : MeanValueSeriesProperties.Mono) (hP : P.HasBoundedNormMultiplicity) (t : ℕ) (M N : ℝ) : ∃ K, ∀ l a : P.P → ℂ,
    (∀ p, ‖a p‖ ≤ M) → (∀ p, ‖l p‖ ≤ N) → ‖PairingExponentialForm l (tr t a)‖ ≤ K := by
  obtain ⟨F, hF, hF0⟩ := tr_fin hM hP t
  refine ⟨Real.exp (∑ _p ∈ F, (|M| * |N| + |M| * |M|)), fun l a ha hl => ?_⟩
  have hs : ∑' p, tr t a p * l p = ∑ p ∈ F, a p * l p := by
    rw [tsum_eq_sum (s := F) fun p h => by simp [hF0 a p h]]
    exact Finset.sum_congr rfl fun p h => by rw [tr_in hM hP _ ((hF p).1 h)]
  rw [PairingExponentialForm, Complex.norm_exp, Real.exp_le_exp, hs, pairing_trunc_trunc_eq_sum hM hP t hF]
  refine (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
  rw [Finset.sum_add_distrib, norm_div, RCLike.norm_ofNat]
  refine add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_))
    ((div_le_self (norm_nonneg _) one_le_two).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)))
  all_goals rw [norm_mul]
  · exact mul_le_mul ((ha p).trans (le_abs_self _)) ((hl p).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)
  · exact mul_le_mul ((ha p).trans (le_abs_self _)) ((ha _).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)

end ArtinGaloisProofs.MeanCoefficientwiseIntegral
