import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaIntegral.ProductIntegral
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.FiniteOrderTateZeta
open ArtinAllFieldsProofs.Z ArtinSoluble.Z.K ArtinAllFieldsLemmas.SchwartzMeanExistence

variable {K : Type} [Field K] [NumberField K] {w : ArtinAllFieldsProofs.Z.FinitePlaceType K} {V : Subgroup (w.adicCompletion K)ˣ}

def phi (V : Subgroup (w.adicCompletion K)ˣ) (c : (w.adicCompletion K)ˣ →* ℂˣ) : w.adicCompletion K → ℂ :=
  fun x => ArtinAllFieldsProofs.Z.fourier w (fU V c) (-x)

variable {c : (w.adicCompletion K)ˣ →* ℂˣ}

theorem schwartz_fourier_restrictedChar (hVo : IsOpen (V : Set (w.adicCompletion K)ˣ)) (hV : ∀ u ∈ V, Valued.v (u : w.adicCompletion K) = 1)
    (hc : IsLocallyConstant c) : ArtinAllFieldsProofs.Z.IsLocalSchwartz w (ArtinAllFieldsProofs.Z.fourier w (fU V c)) :=
  localSchwartz_fourier (schwartz_restrictedChar hVo hV hc) fun x hx => by
    by_cases h : x ∈ Units.val '' (V : Set (w.adicCompletion K)ˣ)
    · obtain ⟨u, hu, rfl⟩ := h
      exact mem_localIntegers_iff_norm_le_one₂.2 (v_le_one_iff.1 (le_of_eq (hV u hu)))
    · exact absurd (restrictedChar_eq_zero_of_notMem c h) hx

theorem localSchwartz_phi (hVo : IsOpen (V : Set (w.adicCompletion K)ˣ)) (hV : ∀ u ∈ V, Valued.v (u : w.adicCompletion K) = 1)
    (hc : IsLocallyConstant c) : ArtinAllFieldsProofs.Z.IsLocalSchwartz w (phi V c) :=
  ⟨(schwartz_fourier_restrictedChar hVo hV hc).1.comp_continuous continuous_neg, (schwartz_fourier_restrictedChar hVo hV hc).2.comp_homeomorph (Homeomorph.neg _)⟩

theorem fourier_phi (hI : ArtinAllFieldsProofs.Z.X.HeadFourierInv) (hVo : IsOpen (V : Set (w.adicCompletion K)ˣ))
    (hV : ∀ u ∈ V, Valued.v (u : w.adicCompletion K) = 1) (hc : IsLocallyConstant c) :
    ArtinAllFieldsProofs.Z.fourier w (phi V c) = fU V c := by
  funext u
  have h := congrFun (hI K w (fU V c) (schwartz_restrictedChar hVo hV hc)) (-u)
  rw [neg_neg] at h
  rw [← h]
  unfold ArtinAllFieldsProofs.Z.fourier
  congr 1
  rw [← mean_neg (localSchwartz_mul_of_isLocallyConstant (localSchwartz_phi hVo hV hc) (isLocallyConstant_localAddChar_mul u))]
  congr 1
  funext x
  simp only [phi, neg_neg, neg_mul, mul_neg]
  rfl

theorem phi_inv (hVo : IsOpen (V : Set (w.adicCompletion K)ˣ)) (hV : ∀ u ∈ V, Valued.v (u : w.adicCompletion K) = 1)
    (hc : IsLocallyConstant c) (x : (w.adicCompletion K)ˣ) {u : (w.adicCompletion K)ˣ} (hu : u ∈ V) :
    phi V c ((x * u : (w.adicCompletion K)ˣ) : w.adicCompletion K) * ArtinAllFieldsProofs.Z.X.quasiCharacterFun c ((x * u : (w.adicCompletion K)ˣ) : w.adicCompletion K) =
      phi V c (x : w.adicCompletion K) * ArtinAllFieldsProofs.Z.X.quasiCharacterFun c (x : w.adicCompletion K) := by
  rw [cfun_units_val, cfun_units_val, phi, phi, Units.val_mul, ← neg_mul, fourier_mul hVo hV hc hu, map_mul, Units.val_mul]
  field_simp

theorem exists_localAbs_le_of_schwartz {h : w.adicCompletion K → ℂ} (hs : ArtinAllFieldsProofs.Z.IsLocalSchwartz w h) :
    ∃ N : ℝ, ∀ x : (w.adicCompletion K)ˣ, h (x : w.adicCompletion K) ≠ 0 → la w x ≤ N := by
  obtain ⟨R, hR⟩ := hs.2.isBounded.exists_norm_le
  obtain ⟨ϖ, hϖ⟩ := exists_unif w
  have h1 : ‖(ϖ : w.adicCompletion K)‖ < 1 := Valued.toNormedField.norm_lt_one_iff.2 (by
    rw [v_eq, hϖ, ← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt]; norm_num)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (ϖ : w.adicCompletion K)) h1).const_mul R
  rw [mul_zero] at ht
  obtain ⟨j, hj⟩ := (ht.eventually (Iio_mem_nhds one_pos)).exists
  refine ⟨(nrm K w : ℝ) ^ (j : ℤ), fun x hx => zpow_le_zpow_right₀ (by exact_mod_cast (one_lt_nrm w).le) ?_⟩
  have hpj : ∀ i : ℕ, lv w (ϖ ^ i) = -i := fun i => logValuation_eq_of_valued_eq (by
    rw [Units.val_pow_eq_pow_val, map_pow, v_eq, hϖ, ← WithZero.coe_pow, ← ofAdd_nsmul]; simp)
  have hle : Valued.v ((ϖ ^ j * x : (w.adicCompletion K)ˣ) : w.adicCompletion K) ≤ 1 := v_le_one_iff.2 (by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, norm_mul, norm_pow, mul_comm]
    exact (mul_le_mul_of_nonneg_right (hR _ (subset_tsupport _ hx)) (pow_nonneg (norm_nonneg _) j)).trans (Set.mem_Iio.1 hj).le)
  rw [v_eq, logValuation_mul₂, hpj, ← WithZero.coe_one, WithZero.coe_le_coe, ← ofAdd_zero, Multiplicative.ofAdd_le] at hle
  omega

theorem isOpenUnits (hVo : IsOpen (V : Set (w.adicCompletion K)ˣ)) (hV : ∀ u ∈ V, Valued.v (u : w.adicCompletion K) = 1) :
    ArtinAllFieldsProofs.Z.X.IsOpenUnits V := ⟨Units.isOpenEmbedding_val.isOpenMap _ hVo, hV⟩

theorem local_P (hI : ArtinAllFieldsProofs.Z.X.HeadFourierInv) (hP : ArtinAllFieldsProofs.Z.X.HeadTateP) (hFE : ArtinAllFieldsProofs.Z.X.HeadTateFE)
    (hVo : IsOpen (V : Set (w.adicCompletion K)ˣ)) (hV : ∀ u ∈ V, Valued.v (u : w.adicCompletion K) = 1)
    (hc : IsLocallyConstant c) {r : ℝ} (hr : ∀ x : (w.adicCompletion K)ˣ, ‖(c x : ℂ)‖ = la w x ^ r) :
    ∀ᶠ s in ArtinAllFieldsProofs.Z.far, HasSum (fun q : (w.adicCompletion K)ˣ ⧸ V =>
      phi V c q.out * ArtinAllFieldsProofs.Z.X.quasiCharacterFun c q.out * localAbsCpow w s q.out) (ArtinAllFieldsProofs.Z.gamma w (ArtinAllFieldsProofs.Z.X.quasiCharacterFun c) s)⁻¹ := by
  have hs := localSchwartz_phi hVo hV hc
  obtain ⟨N, hN⟩ := exists_localAbs_le_of_schwartz hs
  obtain ⟨B, hB⟩ := hs.2.exists_bound_of_continuous hs.1.continuous
  have hfar : ∀ᶠ s : ℂ in ArtinAllFieldsProofs.Z.far, 0 < r + s.re :=
    ((eventually_gt_atTop (-r)).comap Complex.re).mono fun s (h : -r < s.re) => by linarith
  filter_upwards [hfar, hP hFE K w c hc V (isOpenUnits hVo hV) (phi V c) hs
    (by rw [fourier_phi hI hVo hV hc, ← ind_eq]; rfl)] with s hsr hz
  have hsum := summable_classes hVo hV (fun x => phi V c x * ArtinAllFieldsProofs.Z.X.quasiCharacterFun c x) (B := B) (r := r) (N := N) (fun x => by
      rw [norm_mul, cfun_units_val, hr]
      exact mul_le_mul_of_nonneg_right (hB _) (Real.rpow_nonneg (localAbs_pos x).le r))
    (fun x hx => hN x (left_ne_zero_of_mul hx)) hsr
  have hind := localSchwartz_indicator_unitSubgroup hVo hV
  have hmean : ∀ (F : Finset ((w.adicCompletion K)ˣ ⧸ V)) (a : ((w.adicCompletion K)ˣ ⧸ V) → ℂ),
      mean w (fun x => ∑ q ∈ F, a q * ind V (((q.out⁻¹ : (w.adicCompletion K)ˣ) : w.adicCompletion K) * x)) =
        ∑ q ∈ F, a q * mean w (fun x => ind V (((q.out⁻¹ : (w.adicCompletion K)ˣ) : w.adicCompletion K) * x)) := fun F a => by
    rw [(mean_sum F (fun q x => a q * ind V (((q.out⁻¹ : (w.adicCompletion K)ˣ) : w.adicCompletion K) * x)) fun q _ =>
      ⟨(localSchwartz_comp_mul hind (Units.ne_zero q.out⁻¹)).1.comp (a q * ·), (localSchwartz_comp_mul hind (Units.ne_zero q.out⁻¹)).2.mul_left⟩).2]
    exact Finset.sum_congr rfl fun q _ => mean_const_mul _ (localSchwartz_comp_mul hind (Units.ne_zero q.out⁻¹))
  have hzc := zeta_classes hVo hV (phi V c) (ArtinAllFieldsProofs.Z.X.quasiCharacterFun c) (fun x u hu => phi_inv hVo hV hc x hu) hind hmean hsum
  rw [hz, ← ind_eq] at hzc
  rw [mul_left_cancel₀ (mean_ind_ne_zero hVo hV) hzc]
  exact hsum.hasSum

theorem gamma_congr (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) {a b : w.adicCompletion K → ℂ} (h : ∀ x, x ≠ 0 → a x = b x) (s : ℂ) :
    ArtinAllFieldsProofs.Z.gamma w a s = ArtinAllFieldsProofs.Z.gamma w b s := by
  have hz : ∀ φ : w.adicCompletion K → ℂ, ∀ t, zeta w φ a t = zeta w φ b t := fun φ t =>
    tsum_congr fun n => congrArg (_ * ·) (congrArg (mean w) (funext fun x => by
      by_cases hx : x ∈ shell w n
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h x (shell_iff.1 hx).1]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]))
  have hz' : ∀ φ : w.adicCompletion K → ℂ, ∀ t, zeta w φ (fun x => (a x)⁻¹) t = zeta w φ (fun x => (b x)⁻¹) t := fun φ t =>
    tsum_congr fun n => congrArg (_ * ·) (congrArg (mean w) (funext fun x => by
      by_cases hx : x ∈ shell w n
      · simp only [Set.indicator_of_mem hx, h x (shell_iff.1 hx).1]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]))
  have e : ArtinAllFieldsProofs.Z.IsGamma w a = ArtinAllFieldsProofs.Z.IsGamma w b := funext fun G => by
    unfold ArtinAllFieldsProofs.Z.IsGamma
    simp only [hz, hz']
  rw [ArtinAllFieldsProofs.Z.gamma, ArtinAllFieldsProofs.Z.gamma, e]

end ArtinAllFieldsLemmas.FiniteOrderTateZeta
