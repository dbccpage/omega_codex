import Gln.ArtinConjecture.GaloisFields.LFunctions.TestIntegralAtOne.PointwiseIdentity
set_option autoImplicit false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Matrix Filter Metric SymplecticTransfer
open scoped Classical Topology ComplexConjugate
noncomputable section
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SplitInversionFormula ArtinGaloisProofs.WhittakerUnipotentIntegral₂ ArtinGaloisProofs.a5x_one

theorem ArtinGaloisProofs.a5x_one.main (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (n m : ℕ) (hnm : 2 * (m + 1) < n) (hN : IsCompactMeasureNormalized D)
    (V : Set (Matrix (Fin (m + 1)) (Fin (m + 1)) x.K)) (hc : IsCompact V) (hmul : ∀ p ∈ V, ∀ q ∈ V, p * q ∈ V)
    (σ' : LocalCorrespondence.Irr x (m + 1)) (W' : x.G (m + 1) → ℂ) (hW'm : W' ∈ σ'.Wh D.ψ⁻¹) (hS : SpecialD D V W')
    (V₀ : Set (Matrix (Fin n) (Fin n) x.K)) (hV₀ : V₀ ∈ 𝓝 1) :
    ∃ L₀ : ℕ, ∀ (σ : LocalCorrespondence.Irr x n), ∀ W ∈ σ.Wh D.ψ, W 1 = 1 → (∀ g h : x.G n, h.val ∈ V₀ → W (g * h) = W g) →
    (∀ (g p : x.G n), (∃ p' : x.G (m + 1), p'.val ∈ V ∧
        (∀ i, p'.val (Fin.last m) i = if i = Fin.last m then 1 else 0) ∧ p.val = upperLeftBlockEmbed n p'.val) → W (g * p) = W g) →
    ∀ L : ℕ, L₀ ≤ L → ∀ t : ℂ,
      LocalCorrespondence.iwasawaIntegral₂ D (fun a : x.G (m + 1) =>
        WhittakerUnipotentIntegral D n (m + 1) (m + 1) (fun g => LocalCorrespondence.ev (twistedColumnAverage D n m L W) (g.val * upperLeftBlockEmbed n a.val)) * W' a *
          absDetCpow a (t - ((n : ℂ) - (m + 1) - 1) / 2)) = 1 := by
  have hn : m + 1 < n := by omega
  have hle : m + 1 ≤ n := hn.le
  have hW' : Good D.ψ⁻¹ W' := good_of_mem hW'm
  obtain ⟨U', hU', hU'1, hU'W⟩ := hW'.2
  obtain ⟨ε1, ε10, hε1⟩ := a5_avg.radius hU' hU'1
  obtain ⟨O, hOV, hO, hO1⟩ := mem_nhds_iff.1 hV₀
  obtain ⟨ε2, ε20, hε2⟩ := a5_avg.radius (U := (fun g : x.G (m + 1) => (UpperLeftBlockUnit hle g).val) ⁻¹' O)
    (hO.preimage ((Units.continuous_val (M := Matrix (Fin n) (Fin n) x.K)).comp (continuous_Au hle)))
    (show (UpperLeftBlockUnit hle (1 : x.G (m + 1))).val ∈ O by rw [Au_map_one, Units.val_one]; exact hO1)
  have ε0 : 0 < min (min ε1 ε2) 1 := lt_min (lt_min ε10 ε20) one_pos
  obtain ⟨R, hR⟩ := Ann_small D.ne (ball_mem_nhds (0 : x.K) ε0)
  obtain ⟨L₀, hL₀⟩ := pow_unbounded_of_one_lt R (show (1 : ℝ) < x.q by rw [← residueCard_real_eq_natCast]; exact one_lt_residueCard₇ x.v)
  refine ⟨L₀, fun σ W hWm hW1 hW0 hP L hL t => ?_⟩
  have hW : Good D.ψ W := good_of_mem hWm
  set z : ℂ := t - ((n : ℂ) - (m + 1) - 1) / 2
  set s : x.K := (D.ϖ ^ (-(L : ℤ))).val
  have hs : ‖s‖ = (x.q : ℝ) ^ L := by
    rw [norm_uniformizer_zpow_eq_inv_zpow, _root_.inv_zpow', neg_neg, zpow_natCast, residueCard_real_eq_natCast]
  have hs0 : s ≠ 0 := Units.ne_zero _
  have hT : ∀ a, a ∈ Ann D.ψ s → ‖a‖ < min (min ε1 ε2) 1 := fun a ha => mem_ball_zero_iff.1 (hR s (by
    rw [hs]; exact hL₀.le.trans (pow_le_pow_right₀ (by rw [← residueCard_real_eq_natCast]; exact (one_lt_residueCard₇ x.v).le) hL)) ha)
  have hT1 : ∀ a, a ∈ Ann D.ψ s → ‖a‖ < 1 := fun a ha => (hT a ha).trans_le (min_le_right _ _)
  set Vol : ℂ := (D.dx.real (closedBall (0 : x.K) ‖s‖) : ℂ)
  set A : ℂ := (D.dx.real (Ann D.ψ s) : ℂ)
  set I : x.G (m + 1) → ℂ := fun g => W (UpperLeftBlockUnit hle g) * (if ∀ j, g.val (Fin.last m) j -
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) (Fin.last m) j ∈ Ann D.ψ s then Vol ^ (m + 1) else 0) * W' g *
    ((‖g.val.det‖ : ℂ)) ^ z with hI
  have hint : (fun a : x.G (m + 1) =>
      WhittakerUnipotentIntegral D n (m + 1) (m + 1) (fun g => LocalCorrespondence.ev (twistedColumnAverage D n m L W) (g.val * upperLeftBlockEmbed n a.val)) * W' a *
        absDetCpow a z) = I := funext fun a => by
    rw [whittakerUnipotentIntegral_self_eq, Units.val_one, one_mul, ← Au_val_eq_ulG hle a, ev_val, flat_eq D hn hW L s hs a]
    rfl
  rw [hint]
  have : ∀ k, BorelSpace (RamanujanSelberg.KO x.v k) := fun _ => ⟨rfl⟩
  set T : (Fin (m + 1) → ℤ) → ℂ := fun a =>
    (∏ i : Fin (m + 1), (x.q : ℂ) ^ ((((m + 1 : ℕ) : ℤ) - 1 - 2 * i) * a i)) *
      ∫ k, LocalCorrespondence.ev I (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val) ∂D.dk (m + 1)
  set T' : (Fin m → ℤ) → ℂ := fun a =>
    (∏ i : Fin m, (x.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i) * a i)) *
      ∫ k, LocalCorrespondence.ev (fun h : x.G m => LocalCorrespondence.ev W' (QL.d1 h.val) * conj (LocalCorrespondence.ev W' (QL.d1 h.val)))
        (diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val) ∂D.dk m
  have hsupp : Function.support T ⊆ Set.range fun a : Fin m → ℤ => (Fin.snoc a 0 : Fin (m + 1) → ℤ) := by
    intro a ha
    by_cases h0 : a (Fin.last m) = 0
    · refine ⟨Fin.init a, ?_⟩
      show Fin.snoc (Fin.init a) 0 = a
      rw [← h0, Fin.snoc_init_self]
    · refine absurd ?_ ha
      show _ * _ = (0 : ℂ)
      rw [mul_eq_zero]; right
      refine integral_eq_zero_of_ae (ae_of_all _ fun k => ?_)
      show LocalCorrespondence.ev I _ = 0
      rw [ev_t]
      simp only [I]
      rw [if_neg, mul_zero, zero_mul, zero_mul]
      exact fun hh => h0 (last_zero D a k fun j => hT1 _ (hh j))
  have hinj : Function.Injective fun a : Fin m → ℤ => (Fin.snoc a 0 : Fin (m + 1) → ℤ) := fun a b e => by
    simpa using congrArg Fin.init e
  have hterm : ∀ a : Fin m → ℤ, T (Fin.snoc a 0) = (Vol * A) ^ (m + 1) * ((conj (W' 1))⁻¹ * T' a) := fun a => by
    set ta := tA D a
    set d : ℂ := ((‖ta.val.det‖ : ℂ))
    have hd : d ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (GeneralLinearGroup.det_ne_zero ta))
    set Ψ : RamanujanSelberg.KO x.v m → ℂ := fun k => W (UpperLeftBlockUnit hle (MirabolicElement₂ (ta * k.1) 0)) * W' (MirabolicElement₂ (ta * k.1) 0)
    have hMc : Continuous fun k : RamanujanSelberg.KO x.v m => MirabolicElement₂ (ta * k.1) 0 :=
      continuous_Mb_zero.comp (continuous_const.mul continuous_subtype_val)
    have hΨc : Continuous Ψ := ((Good.cont hW).comp ((continuous_Au hle).comp hMc)).mul ((Good.cont hW').comp hMc)
    have hfun : ∀ k : RamanujanSelberg.KO x.v (m + 1), LocalCorrespondence.ev I (diagonal (fun i => (D.ϖ ^ (Fin.snoc a 0 : Fin (m + 1) → ℤ) i).val) * k.1.val) =
        (LastRowNearUnitVectorSet D s m).indicator (fun k => Vol ^ (m + 1) * d ^ z * Ψ (pr hT1 k)) k := fun k => by
      rw [ev_t, tA_snoc_zero_eq_Mb]
      simp only [I]
      have hrow : ∀ j, (MirabolicElement₂ ta 0 * k.1).val (Fin.last m) j = k.1.val (Fin.last m) j := fun j => by
        show ((MirabolicElement₂ ta 0).val * k.1.val) (Fin.last m) j = _
        simp [Mb_val_eq_B4, Matrix.mul_apply, Fin.sum_univ_castSucc]
      by_cases hk : k ∈ LastRowNearUnitVectorSet D s m
      · rw [Set.indicator_of_mem hk, if_pos fun j => by rw [hrow]; exact hk j]
        obtain ⟨M, hM, ek⟩ := near_split (s := s) hT1 ε0.le (fun b hb => (hT b hb).le) hk
        have hdk : ‖k.1.val.det‖ = 1 := norm_det_eq_one_of_integral k
        have hdM : ‖M.val.det‖ = 1 := by
          rwa [ek, Units.val_mul, det_mul, norm_mul, Mb_val_eq_B4, det_mirabolicBlock, norm_det_eq_one_of_integral, one_mul] at hdk
        have hdg : ((‖(MirabolicElement₂ ta 0 * k.1).val.det‖ : ℂ)) = d := by
          rw [Units.val_mul, det_mul, norm_mul, hdk, mul_one, Mb_val_eq_B4, det_mirabolicBlock]
        rw [hdg]
        have h1 : W' (MirabolicElement₂ ta 0 * k.1) = W' (MirabolicElement₂ ta 0 * MirabolicElement₂ (pr hT1 k).1 (upperRightColumn k)) := by
          rw [ek, ← mul_assoc]
          exact hU'W _ _ (hε1 _ fun i j => (hM i j).trans ((min_le_left _ _).trans (min_le_left _ _)))
        have h2 : W (UpperLeftBlockUnit hle (MirabolicElement₂ ta 0 * k.1)) = W (UpperLeftBlockUnit hle (MirabolicElement₂ ta 0 * MirabolicElement₂ (pr hT1 k).1 (upperRightColumn k))) := by
          rw [ek, ← mul_assoc, Au_map_mul hle (MirabolicElement₂ ta 0 * MirabolicElement₂ (pr hT1 k).1 (upperRightColumn k)) M]
          exact hW0 _ _ (hOV (hε2 M fun i j => (hM i j).trans ((min_le_left _ _).trans (min_le_right _ _))))
        rw [h1, h2, mirabolicElement_mul, Mb_eq_Mb_one_mul_Mb_zero]
        linear_combination (Vol ^ (m + 1) * d ^ z) * pair_left hW hW' hle (UU_Mb_of_UU isUnitriangularElement_one _) (MirabolicElement₂ (ta * (pr hT1 k).1) 0)
      · rw [Set.indicator_of_notMem hk, if_neg, mul_zero, zero_mul, zero_mul]
        exact fun hh => hk fun j => by have := hh j; rwa [hrow] at this
    show _ * _ = _
    simp only [hfun]
    rw [integral_indicator (Hs_clopen D s).isOpen.measurableSet, integral_const_mul, slice hT1 hN Ψ hΨc, weight]
    show _ = (Vol * A) ^ (m + 1) * ((conj (W' 1))⁻¹ * (_ * _))
    simp only [ev_t, ev_d1_eq_apply_Mb]
    rw [← integral_const_mul]
    have hpt : ∀ k : RamanujanSelberg.KO x.v m, d ^ z * d⁻¹ * Ψ k =
        (conj (W' 1))⁻¹ * (W' (MirabolicElement₂ (ta * k.1) 0) * conj (W' (MirabolicElement₂ (ta * k.1) 0))) := fun k => by
      rw [← pointwise D hc hmul hW' hS hle hW hW1 hP z (ta * k.1),
        show ‖(ta * k.1).val.det‖ = ‖ta.val.det‖ by rw [Units.val_mul, det_mul, norm_mul, norm_det_eq_one_of_integral, mul_one]]
      simp only [Ψ, d]; ring
    simp only [integral_const_mul]
    have he : d ^ z * d⁻¹ * ∫ k, Ψ k ∂D.dk m =
        (conj (W' 1))⁻¹ * ∫ k, W' (MirabolicElement₂ (ta * k.1) 0) * conj (W' (MirabolicElement₂ (ta * k.1) 0)) ∂D.dk m := by
      rw [← integral_const_mul, ← integral_const_mul]; simp only [hpt]
    linear_combination ((∏ i : Fin m, (x.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i) * a i)) * Vol ^ (m + 1) * A ^ (m + 1)) * he
  show ∑' a, T a = 1
  rw [← hinj.tsum_eq hsupp]
  simp only [hterm, tsum_mul_left]
  obtain ⟨-, -, hW'1, hkir⟩ := hS
  rw [show ∑' a, T' a = kirillovInnerProduct D W' W' from rfl, hkir, inv_mul_cancel₀ ((map_ne_zero _).2 hW'1), mul_one,
    vol_one D hs0, one_pow]

theorem ArtinGalois.EllipticWhittakerLocal.x4one_holds : ArtinGalois.EllipticWhittakerLocal.X4one := by
  unfold ArtinGalois.EllipticWhittakerLocal.X4one ArtinGalois.EllipticWhittakerLocal.X4oneSt
  intro x D n m hnm hN V _ hc hmul σ' W' hW' hS V₀ hV₀
  exact ArtinGaloisProofs.a5x_one.main x D n m hnm hN V hc hmul σ' W' hW' hS V₀ hV₀
