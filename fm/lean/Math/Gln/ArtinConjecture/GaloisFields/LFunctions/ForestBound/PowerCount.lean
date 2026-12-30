import Gln.ArtinConjecture.GaloisFields.LFunctions.ForestBound.FamilyBound
set_option autoImplicit false
open MeasureTheory Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6Rest
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

theorem final_arith (U K32 Q I₂ Cp Kk c0 card : ℝ) (R A nB m r n s : ℕ) (hU : 1 ≤ U) (hK32 : 0 ≤ K32) (hQI : 0 ≤ Q * I₂)
    (hCp : 0 ≤ Cp) (hm : m ≤ R) (hr : r ≤ 2 * A) (hn : n ≤ nB) (hs : s ≤ r) (hcard : 0 ≤ card ∧ card ≤ 4 ^ (2 ^ R))
    (hc0 : 0 ≤ c0 ∧ c0 ≤ 1) (hKk : 0 ≤ Kk ∧ Kk ≤ U) :
    c0 * ((U ^ (m * m + m) * U ^ (r + n) * card * (2 * U) ^ m * (K32 * U ^ m)) * 2 ^ ((m : ℝ) * Cp) * (Q * Kk * I₂) ^ s) ≤
      (4 ^ (2 ^ R) * 2 ^ R * K32 * 2 ^ ((R : ℝ) * Cp) * (max 1 (Q * I₂)) ^ (2 * A)) * U ^ (R * R + 3 * R + 4 * A + nB + 1) := by
  have hU0 : 0 ≤ U := zero_le_one.trans hU
  have e1 : (U ^ (m * m + m) * U ^ (r + n) * card * (2 * U) ^ m * (K32 * U ^ m)) * 2 ^ ((m : ℝ) * Cp) * (Q * Kk * I₂) ^ s =
      (U ^ (m * m + m + (r + n) + m + m)) * (card * 2 ^ m * K32 * 2 ^ ((m : ℝ) * Cp) * ((Q * I₂) ^ s * Kk ^ s)) := by
    rw [mul_pow, pow_add, pow_add, pow_add, pow_add, mul_pow (Q * Kk) I₂, mul_pow Q Kk]; ring
  rw [e1]
  have b1 : U ^ (m * m + m + (r + n) + m + m) * Kk ^ s ≤ U ^ (R * R + 3 * R + 4 * A + nB + 1) := by
    calc U ^ (m * m + m + (r + n) + m + m) * Kk ^ s ≤ U ^ (m * m + m + (r + n) + m + m) * U ^ s :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hKk.1 hKk.2 s) (by positivity)
      _ = U ^ (m * m + m + (r + n) + m + m + s) := by rw [← pow_add]
      _ ≤ U ^ (R * R + 3 * R + 4 * A + nB + 1) := by
          refine pow_le_pow_right₀ hU ?_
          have : m * m ≤ R * R := Nat.mul_le_mul hm hm
          omega
  have b2 : (Q * I₂) ^ s ≤ (max 1 (Q * I₂)) ^ (2 * A) := by
    calc (Q * I₂) ^ s ≤ (max 1 (Q * I₂)) ^ s := pow_le_pow_left₀ hQI (le_max_right _ _) s
      _ ≤ (max 1 (Q * I₂)) ^ (2 * A) := pow_le_pow_right₀ (le_max_left _ _) (by omega)
  have b3 : (2 : ℝ) ^ m ≤ 2 ^ R := pow_le_pow_right₀ (by norm_num) hm
  have b4 : (2 : ℝ) ^ ((m : ℝ) * Cp) ≤ 2 ^ ((R : ℝ) * Cp) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hCp)
  have hKs : 0 ≤ Kk ^ s := pow_nonneg hKk.1 s
  have hQs : 0 ≤ (Q * I₂) ^ s := pow_nonneg hQI s
  calc c0 * (U ^ (m * m + m + (r + n) + m + m) * (card * 2 ^ m * K32 * 2 ^ ((m : ℝ) * Cp) * ((Q * I₂) ^ s * Kk ^ s)))
      ≤ 1 * (U ^ (m * m + m + (r + n) + m + m) * (card * 2 ^ m * K32 * 2 ^ ((m : ℝ) * Cp) * ((Q * I₂) ^ s * Kk ^ s))) :=
        mul_le_mul_of_nonneg_right hc0.2 (by have := hcard.1; positivity)
    _ = (card * 2 ^ m * K32 * 2 ^ ((m : ℝ) * Cp) * (Q * I₂) ^ s) * (U ^ (m * m + m + (r + n) + m + m) * Kk ^ s) := by ring
    _ ≤ (4 ^ (2 ^ R) * 2 ^ R * K32 * 2 ^ ((R : ℝ) * Cp) * (max 1 (Q * I₂)) ^ (2 * A)) *
          U ^ (R * R + 3 * R + 4 * A + nB + 1) := by
        have hc := hcard.1
        gcongr
        exact hcard.2

theorem rest_main (hFR : ArtinGalois.FactorConvergenceClaims.IntegrandFactorsEntire) (hFL : ArtinGalois.FactorConvergenceClaims.LegSizeBounds) (hFM : ArtinGalois.FactorConvergenceClaims.IntegrandMeasurableOnContours) (hCh : ArtinGalois.MeanValueIntermediateSteps.ChoiceEx) : ArtinGalois.MeanValueTheory.Rest := by
  intro hT h61 h62 h63 _
  have hMono := hT.1.1
  have hPoint := hT.1.2.2.2.2.2.2
  have hCut := hT.2.2.1
  have h61E := hT.2.2.2.2.2.1
  intro c
  obtain ⟨C1, h61c⟩ := h61 c
  obtain ⟨e62, h62c⟩ := h62 c
  obtain ⟨C3, e63, h63c⟩ := h63 c
  obtain ⟨CM, hFMc⟩ := hFM hT hCh hFR c
  obtain ⟨-, G, -, -, hGk, hGb⟩ := hCut
  set Cp := max C3 0 with hCp
  set rr : ℕ := ⌈(c.R : ℝ) * Cp⌉₊ + 2 with hrr
  obtain ⟨Kkk, hKkk⟩ := hGb rr 1
  refine ⟨max e62 e63, fun e₁ he₁ => ⟨0, fun e₂ he₂ => ?_⟩⟩
  obtain ⟨N63, h63e⟩ := h63c e₁ (le_of_max_le_right he₁)
  refine ⟨max N63 ⌈2 * e₁⌉₊, fun B W hN hW nB => ?_⟩
  intro ε hε
  set E : ℕ := c.R * c.R + 3 * c.R + 4 * c.A + nB + 1 with hE
  have hE0 : (0 : ℝ) < E := by positivity
  set ε' := ε / E with hε'
  have hε'0 : 0 < ε' := div_pos hε hE0
  have hMB := hMono B.toPlaces hW.pl
  obtain ⟨⟨K1, T1, hK1, h61L⟩, h61S⟩ := h61c B W hW
  obtain ⟨Kw0, Tw, hKw0, h61W⟩ := h61S ε' hε'0
  obtain ⟨K62, T62, hK62, h62W⟩ := h62c e₁ (le_of_max_le_left he₁) B W hW (ε' / 2) (by positivity)
  obtain ⟨-, h63S⟩ := h63e B W (le_of_max_le_left hN) hW nB
  obtain ⟨K63, T63, auxConst_nonneg, h63W⟩ := h63S ε' hε'0
  obtain ⟨hFLs, M₀, hM₀⟩ := hFL hT B c W hW nB
  obtain ⟨KL, TL, hKL, hFLW⟩ := hFLs ε' hε'0
  obtain ⟨KM, TM, hKM, hFMW⟩ := hFMc B W hW
  obtain ⟨-, hE2, -⟩ := h61E B c W hW nB
  obtain ⟨K61, T61, -, hE61⟩ := hE2 1 one_pos
  obtain ⟨K32, hK32⟩ := hW.a3.l32 M₀
  set K32' := max K32 1
  set Kkk' := max Kkk 0
  set Q := Real.exp (4 * e₂)
  set I₂ := ∫ x : ℝ, (1 + |x|) ^ (-2 : ℝ)
  have hI₂ : 0 ≤ I₂ := integral_nonneg fun x => by positivity
  set Kst := 1 + 2 * K63 * 2 ^ Cp + Kw0 + KL + K62 * (2 / ε') + Kkk' / (4 * ε') with hKst
  set Tthr := Real.exp (3 / c.ϑ + 4) + 2
  refine ⟨(4 ^ (2 ^ c.R) * 2 ^ c.R * K32' * 2 ^ ((c.R : ℝ) * Cp) * (max 1 (Q * I₂)) ^ (2 * c.A)) * Kst ^ E,
    max (max (max T1 Tw) (max T62 T63)) (max (max TL TM) (max T61 Tthr)), by positivity, ?_⟩
  intro i hi M hChM a₀ n r med lg hLegs m hm d hvd hR
  have hTs := hi
  simp only [max_le_iff] at hTs
  obtain ⟨⟨⟨hT1, hTw⟩, ⟨hT62, hT63⟩⟩, ⟨⟨hTL, hTM⟩, ⟨hT61, hTthr⟩⟩⟩ := hTs
  have hϑ0 : 0 < c.ϑ := by unfold Consts.ϑ; positivity
  have hTgt : 1 < W.T i := by
    have := Real.exp_pos (3 / c.ϑ + 4); simp only [Tthr] at hTthr; linarith
  have hT0 : 0 < W.T i := by linarith
  have h𝓛 : 3 / c.ϑ + 4 ≤ W.𝓛 i := by
    unfold TowerWithFamilies.𝓛
    rw [← Real.log_exp (3 / c.ϑ + 4)]
    exact Real.log_le_log (Real.exp_pos _) (by simp only [Tthr] at hTthr; linarith)
  have h𝓛0 : 0 < W.𝓛 i := by
    have : 0 < 3 / c.ϑ := by positivity
    linarith
  have hιdef : W.ι i = 1 / W.𝓛 i := rfl
  have hι0 : 0 < W.ι i := by rw [hιdef]; positivity
  have hϑι : 3 * W.ι i ≤ c.ϑ := by
    rw [hιdef, mul_one_div, div_le_iff₀ h𝓛0]
    have : 3 / c.ϑ ≤ W.𝓛 i := by linarith
    rw [div_le_iff₀ hϑ0] at this; linarith
  have hι4 : 4 * W.ι i ≤ 1 := by
    rw [hιdef, mul_one_div, div_le_iff₀ h𝓛0]
    have : 0 < 3 / c.ϑ := by positivity
    linarith
  have hX1 : 1 ≤ W.X i := one_le_pow₀ hTgt.le
  have hNe : W.T i ^ e₁ ≤ W.X i ^ (1 / 2 : ℝ) := by
    unfold TowerWithFamilies.X
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    refine Real.rpow_le_rpow_of_exponent_le hTgt.le ?_
    have h1 : (⌈2 * e₁⌉₊ : ℝ) ≤ W.N := by exact_mod_cast (le_of_max_le_right hN)
    have h2 : 2 * e₁ ≤ ⌈2 * e₁⌉₊ := Nat.le_ceil _
    linarith
  set Tε := W.T i ^ ε' with hTε
  have hTε1 : 1 ≤ Tε := Real.one_le_rpow hTgt.le hε'0.le
  set U := Kst * Tε with hUdef
  have hKst1 : 1 ≤ Kst := by
    have : 0 ≤ 2 * K63 * 2 ^ Cp := by positivity
    have : 0 ≤ Kkk' / (4 * ε') := by positivity
    have : 0 ≤ K62 * (2 / ε') := by positivity
    simp only [hKst]; linarith
  have hU1 : 1 ≤ U := one_le_mul_of_one_le_of_one_le hKst1 hTε1
  have hTε0 : 0 ≤ Tε := zero_le_one.trans hTε1
  have hsplit : Tε = W.T i ^ (ε' / 2) * W.T i ^ (ε' / 2) := by
    rw [← Real.rpow_add hT0, add_halves]
  have hU0 : 0 ≤ U := zero_le_one.trans hU1
  have hle : ∀ x : ℝ, 0 ≤ x → x ≤ Kst → x * Tε ≤ U := fun x hx h => mul_le_mul_of_nonneg_right h hTε0
  have hcp1 : 1 ≤ (2 : ℝ) ^ Cp := Real.one_le_rpow (by norm_num) (le_max_right _ _)
  have hlog : W.𝓛 i ≤ W.T i ^ (ε' / 2) / (ε' / 2) := Real.log_le_rpow_div hT0.le (by positivity)
  have hlog' : W.𝓛 i ≤ Tε / ε' := Real.log_le_rpow_div hT0.le hε'0
  obtain ⟨o₀, hΓ, hint, -⟩ := hPoint B c W hW i
  have hrho : ∀ κ, IsAdmissibleKind W c i M κ → 0 < rho W κ := fun κ hκ => by
    have h := (h61L i hT1 M hChM).1 κ hκ
    have : 0 < W.T i ^ (-C1) := Real.rpow_pos_of_pos hT0 _
    exact pos_of_mul_pos_right (this.trans_le h) hK1.le
  have hcardm : (Fintype.card (Set (Fin m) → Fin 4) : ℝ) ≤ 4 ^ (2 ^ c.R) := by
    rw [Fintype.card_fun, Fintype.card_set, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm)
  have hfam : ∀ θ : d.s → ℝ, ‖fsum W c i e₁ M a₀ med lg d (groupVariables W i d θ)‖ ≤
      (U ^ (m * m + m) * U ^ (r + n) * (Fintype.card (Set (Fin m) → Fin 4) : ℝ) * (2 * U) ^ m * (K32' * U ^ m)) *
        (2 + ∑ l, |θ l|) ^ ((m : ℝ) * max C3 0) := fun θ => fam_bound W c i e₁ M a₀ nB med lg d hT hFR hW hvd hR hm hLegs
    (fun p => (hMB.1 p).1 |> fun h => ⟨h, (hMB.1 p).2.1, (hMB.1 p).2.2.2⟩) (fun Y => (hMB.2.1 Y).1)
    hTgt hϑι hι4 hNe hX1 U C3 (K63 * Tε) (Kw0 * Tε) (KL * Tε) (K62 * W.T i ^ (ε' / 2)) K32' M₀ hU1 (by positivity)
    ⟨by
      have : 2 * K63 ≤ Kst := by
        have : 2 * K63 ≤ 2 * K63 * 2 ^ Cp := le_mul_of_one_le_right (by positivity) hcp1
        have : 0 ≤ Kkk' / (4 * ε') := by positivity
        have : 0 ≤ K62 * (2 / ε') := by positivity
        simp only [hKst]; linarith
      have := hle _ (by positivity) this; linarith,
     by
      have : K63 * 2 ^ Cp ≤ Kst := by
        have : 0 ≤ Kkk' / (4 * ε') := by positivity
        have : 0 ≤ K62 * (2 / ε') := by positivity
        have : 0 ≤ K63 * 2 ^ Cp := by positivity
        simp only [hKst]; linarith
      have := hle _ (by positivity) this; linarith⟩
    ⟨by positivity, hle _ hKw0.le (by
        have : 0 ≤ Kkk' / (4 * ε') := by positivity
        have : 0 ≤ K62 * (2 / ε') := by positivity
        have : 0 ≤ 2 * K63 * 2 ^ Cp := by positivity
        simp only [hKst]; linarith)⟩
    (hle _ hKL.le (by
        have : 0 ≤ Kkk' / (4 * ε') := by positivity
        have : 0 ≤ K62 * (2 / ε') := by positivity
        have : 0 ≤ 2 * K63 * 2 ^ Cp := by positivity
        simp only [hKst]; linarith))
    ⟨by positivity, by
      have h1 : K62 * W.T i ^ (ε' / 2) * W.𝓛 i ≤ K62 * W.T i ^ (ε' / 2) * (W.T i ^ (ε' / 2) / (ε' / 2)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have h2 : K62 * W.T i ^ (ε' / 2) * (W.T i ^ (ε' / 2) / (ε' / 2)) = K62 * (2 / ε') * Tε := by
        rw [hsplit]; ring
      have h3 : K62 * (2 / ε') ≤ Kst := by
        have : 0 ≤ Kkk' / (4 * ε') := by positivity
        have : 0 ≤ 2 * K63 * 2 ^ Cp := by positivity
        simp only [hKst]; linarith
      linarith [hle _ (by positivity) h3]⟩
    (by positivity)
    (h63W i hT63 M hChM)
    (fun ξ hξ => ((h61W i hTw M hChM) ξ hξ).1) hrho
    (fun a ht hs α ξ x hx hle' => ((hFLW i hTL a ht hs α ξ x hx).1 hle').1)
    (fun g hg half hh => h62W i hT62 M hChM g hg 1 (Or.inl rfl) half hh)
    (fun a ht => by have := (hE61 i hT61 a ht).2.2; linarith)
    (fun ζ hζ => ((hFMW i hTM M hChM).2.2.1 ζ hζ).1)
    (fun ξ α hx => hM₀ i m ξ α a₀ hm hLegs.2.2.1.1 hx)
    (fun a ha => ((hK32 i).1 a ha).trans (le_max_left _ _)) hΓ o₀ hint θ
  have hKkk' : ∀ α : ℂ, |α.re| ≤ 1 → ‖G α‖ ≤ Kkk' * (1 + ‖α‖) ^ (-(rr : ℝ)) := fun α h =>
    (hKkk α h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hCp0 : 0 ≤ Cp := le_max_right _ _
  have hP0 : 0 ≤ (m : ℝ) * Cp := mul_nonneg (Nat.cast_nonneg _) hCp0
  have hPr : (m : ℝ) * Cp + 2 ≤ rr := by
    have h1 : (m : ℝ) * Cp ≤ (c.R : ℝ) * Cp := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hCp0
    have h2 : (c.R : ℝ) * Cp ≤ ⌈(c.R : ℝ) * Cp⌉₊ := Nat.le_ceil _
    simp only [hrr]; push_cast; linarith
  have hKk0 : 0 ≤ Kkk' / (4 * W.ι i) := div_nonneg (le_max_right _ _) (by positivity)
  have hK32'0 : 0 ≤ K32' := le_trans zero_le_one (le_max_right _ _)
  have hA0 : 0 ≤ U ^ (m * m + m) * U ^ (r + n) * (Fintype.card (Set (Fin m) → Fin 4) : ℝ) * (2 * U) ^ m *
      (K32' * U ^ m) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hU0 _) (pow_nonneg hU0 _)) (Nat.cast_nonneg _))
      (pow_nonneg (by linarith) _)) (mul_nonneg hK32'0 (pow_nonneg hU0 _))
  have hth := theta_bound W c i e₁ e₂ M a₀ med lg d
    (U ^ (m * m + m) * U ^ (r + n) * (Fintype.card (Set (Fin m) → Fin 4) : ℝ) * (2 * U) ^ m * (K32' * U ^ m))
    ((m : ℝ) * Cp) (Kkk' / (4 * W.ι i)) Q hA0 hP0 hKk0 (Real.exp_pos _).le (fun x => (Q_eq (W.T i) e₂ hTgt x).le)
    (fun x => norm_kk_le_mul_rpow_neg G hGk Kkk' rr hKkk' (W.ι i) hι0 hι4 ((m : ℝ) * Cp + 2) hPr x) hfam
  have hr : r ≤ 2 * c.A := hLegs.1
  have hn : n ≤ nB := by have := hLegs.2.1; simpa using this
  have hs : Fintype.card d.s ≤ r := by simpa using d.s.card_le_univ
  have hc0 : ‖((2 * Real.pi : ℂ) ^ (m + d.s.card))⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_pow]
    have h2 : (1 : ℝ) ≤ ‖(2 * Real.pi : ℂ)‖ := by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith [Real.pi_gt_three]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ h2)
  have hKkU : Kkk' / (4 * W.ι i) ≤ U := by
    have e : Kkk' / (4 * W.ι i) = Kkk' / 4 * W.𝓛 i := by rw [hιdef, mul_one_div, div_div_eq_mul_div]; ring
    rw [e]
    have h1 : Kkk' / 4 * W.𝓛 i ≤ Kkk' / 4 * (Tε / ε') := mul_le_mul_of_nonneg_left hlog' (by positivity)
    have h2 : Kkk' / 4 * (Tε / ε') = Kkk' / (4 * ε') * Tε := by ring
    have h3 : Kkk' / (4 * ε') ≤ Kst := by
      have : 0 ≤ K62 * (2 / ε') := by positivity
      have : 0 ≤ 2 * K63 * 2 ^ Cp := by positivity
      simp only [hKst]; linarith
    have h4 := hle (Kkk' / (4 * ε')) (div_nonneg (le_max_right _ _) (by positivity)) h3
    exact (h1.trans_eq h2).trans h4
  have hfin := final_arith U K32' Q I₂ Cp (Kkk' / (4 * W.ι i)) _ _ c.R c.A nB m r n (Fintype.card d.s) hU1
    (le_trans zero_le_one (le_max_right _ _)) (mul_nonneg (Real.exp_pos _).le hI₂) hCp0 hm hr hn hs ⟨Nat.cast_nonneg _, hcardm⟩
    ⟨norm_nonneg _, hc0⟩ ⟨hKk0, hKkU⟩
  refine hth.trans (hfin.trans (le_of_eq ?_))
  have hT' : (W.T i ^ ε') ^ E = W.T i ^ ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le, hε', div_mul_cancel₀ _ hE0.ne']
  have hUE : U ^ E = Kst ^ E * W.T i ^ ε := by
    rw [hUdef, mul_pow, hTε, hT']
  rw [hUE]; ring

end ArtinGaloisProofs.A6Rest
