import Gln.ArtinConjecture.GaloisFields.LFunctions.BracketIntegral.Part11
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped Classical ComplexConjugate Topology
noncomputable section
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation ArtinGaloisProofs.EmptyConfigurationTerm

theorem ArtinGalois.CoefficientwiseIntegralClaims.bracket_integral_identity_holds : ArtinGalois.CoefficientwiseIntegralClaims.FlatImpliesSecondMeanFormula := by
  intro hFR hyp309 h71 _ _
  obtain ⟨⟨hm, -, hpo, htriv, hmean, -, hpoint⟩, -, hcut, -, -, h61, -⟩ := hyp309
  obtain ⟨G, hGd, -, hGk, hGb⟩ := hcut.2
  obtain ⟨Kη, hKη0, hKη⟩ := ηlo_bd
  intro B c Y p hA hY hcl
  obtain ⟨f₂, hf₂⟩ := hFR B c Y p hA hY hcl
  refine ⟨max f₂ 0, fun e₂ he₂ => ?_⟩
  obtain ⟨f₃, hf₃⟩ := hf₂ e₂ ((le_max_left _ _).trans he₂)
  have he₂0 : 0 ≤ e₂ := (le_max_right _ _).trans he₂
  obtain ⟨C', hC'⟩ := h71 c e₂ he₂0
  refine ⟨max f₃ 0, fun e₃ he₃ => ?_⟩
  obtain ⟨f₄, hf₄⟩ := hf₃ e₃ ((le_max_left _ _).trans he₃)
  have he₃0 : 0 ≤ e₃ := (le_max_right _ _).trans he₃
  set n₀ := p.natDegree with hn₀
  refine ⟨max f₄ ((BracketExponent B c (hh B n₀) e₂ e₃ 0 (max C' 0) + 1) / (c.ϑ / 10)), fun e₄ he₄ => ?_⟩
  obtain ⟨r, N₀, hW⟩ := hf₄ e₄ ((le_max_left _ _).trans he₄)
  refine ⟨max r 2, N₀, fun W hN ax => ?_⟩
  obtain ⟨KF, TF, -, hF⟩ := hW W hN ax
  have hϑ : 0 < c.ϑ := (hmean B c W ax.pl ax.a3).1
  have hϑ1 : c.ϑ ≤ 1 := by
    rw [Consts.ϑ]
    exact div_le_one_of_le₀ (le_add_of_nonneg_left (by positivity)) (by positivity)
  have hexpo : BracketExponent B c (hh B n₀) e₂ e₃ e₄ (max C' 0) ≤ -1 := by
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < c.ϑ / 10)).1 ((le_max_right _ _).trans he₄)
    simp only [BracketExponent] at h ⊢
    linarith
  obtain ⟨⟨K61, hK61⟩, hsm, -⟩ := h61 B c W ax 1
  obtain ⟨K1, T1, -, hT1'⟩ := hsm 1 one_pos
  obtain ⟨Kβ, T2, -, hT2⟩ := hC' B W ax 1
  set M := max K61 0 with hMdef
  set M1 := 2 * (Fintype.card (ThetaPartIndex (hh B n₀)) : ℝ) * M with hyp210
  obtain ⟨Kb, hKb⟩ := ax.a3.l32 M1
  obtain ⟨K3, hK3⟩ := htriv B.toPlaces ax.pl (M1 ^ 2) 0 1 le_rfl one_pos
  obtain ⟨Ks, hKs⟩ := ax.a3.sup
  obtain ⟨KG, hKG⟩ := hGb 2 c.ϑ
  refine ⟨((2 * c.A + 1 : ℕ) : ℝ) ^ 2 *
      |Cst B c W.N (hh B n₀) (σ W) (max Kb 0) (max K3 0) (max Ks 1) (max Kβ 1) (|KG|) Kη| + 1,
    max (max TF T1) (max T2 (max 3 (Real.exp (20 / c.ϑ)))), by positivity, fun i hi => ?_⟩
  simp only [max_le_iff] at hi
  obtain ⟨⟨hiF, hi1⟩, hi2, hi3, hie⟩ := hi
  intro vdm ψ η j hAdm u u' g hu hu' _ _ hg hgn
  obtain ⟨o₀, -, -, hpt⟩ := hpoint B c W ax i
  obtain ⟨hT, hT'⟩ : (1 : ℝ) ≤ W.T i ∧ 2 ≤ W.T i := ⟨by linarith, by linarith⟩
  have hL : 20 / c.ϑ ≤ W.𝓛 i := (Real.le_log_iff_exp_le (by linarith)).2 hie
  have hL0 : 0 < W.𝓛 i := lt_of_lt_of_le (by positivity) hL
  have hιy : W.ι i ≤ c.ϑ / 20 := by
    rw [TowerWithFamilies.ι, div_le_iff₀ hL0]
    rw [div_le_iff₀ hϑ] at hL
    linarith
  have hX : 1 ≤ W.X i := one_le_pow₀ hT
  have x : Fixed W c i Y M M1 (max Kb 0) (max K3 0) (max Ks 1) (max Kβ 1) (max C' 0) (|KG|) Kη e₂ G :=
    { hm := hm, hpo := hpo, hmean := hmean, ax := ax, ϑ := hϑ, ϑ1 := hϑ1, hY := hY, T2 := hT', L0 := hL0, ιy := hιy
      ι1 := by linarith
      good := fun a ha => ⟨fun q => (hK61 i a ha q).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)), ((hT1' i hi1) a ha).1, by simpa using ((hT1' i hi1) a ha).2.1⟩
      Kb0 := le_max_right _ _
      l32 := fun F l hl hF a ha y hy hs => by
        refine (((hKb i).2 l hl F hF).2 a ha y hy hs).trans ?_
        have : 0 ≤ W.integralLpNorm 2 F := Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _
        have := Real.rpow_nonneg (zero_le_one.trans hl) y
        gcongr
        exact le_max_left _ _
      K30 := le_max_right _ _
      triv := fun a Z s hZ ha hs => by
        refine ((hK3 0 a Z s hZ (fun q => ⟨by simpa using sq_nonneg M1, by simpa using ha q⟩) hs).2).trans ?_
        norm_num
        gcongr
        exact le_max_left _ _
      Ks1 := le_max_right _ _
      sup := fun l hl f hf z => by
        refine (hKs i l hl f hf z).trans ?_
        have : 0 ≤ W.integralLpNorm 2 f := Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _
        gcongr
        exact le_max_left _ _
      Kβ1 := le_max_right _ _
      C10 := le_max_right _ _
      bias := fun v hv => by
        obtain ⟨b1, b2⟩ := (hT2 i hi2).2 (part 0 (W.X i ^ c.A) W.φ) (tame_part _ hm ax.pl) v
          (Or.inr ⟨hv, fun q hq => by simp [part, not_le.2 hq]⟩)
        have hT0 : 0 ≤ W.T i ^ e₂ := Real.rpow_nonneg (by linarith) _
        refine ⟨((hpo B c W ax.pl ax.a3).2 i).2.1 (mul_le_mul_of_nonneg_right (le_max_left _ _) hT0) b1, b2.trans ?_⟩
        have h1 : W.X i ^ (-v.re / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX (by linarith)
        have h2 : W.T i ^ C' ≤ W.T i ^ max C' 0 := Real.rpow_le_rpow_of_exponent_le hT (le_max_left _ _)
        calc _ ≤ max Kβ 1 * W.T i ^ max C' 0 * 1 := by
              gcongr
              exact le_max_left _ _
          _ = _ := mul_one _
      Gd := hGd
      QuotientFormula := hGk
      StripBound₃ := fun α hα => by
        refine (hKG α hα).trans (mul_le_mul (le_abs_self _) ?_ (Real.rpow_nonneg (by positivity) _) (abs_nonneg _))
        rw [Real.rpow_neg (by positivity), show ((2 : ℕ) : ℝ) = (2 : ℕ) from rfl, Real.rpow_natCast, w1]
        refine inv_anti₀ (by positivity) ?_
        nlinarith [Complex.abs_im_le_norm α, abs_nonneg α.im, sq_abs α.im]
      Kη0 := hKη0
      eta := fun y t hy => hKη B W i hT y t hy ((abs_nonneg y).trans hy |> fun _ => div_nonneg (by
        have : (0 : ℝ) < A₁ B := by exact_mod_cast (show 0 < A₁ B by simp [A₁])
        unfold δ₁; positivity) (Nat.cast_nonneg _)) }
  obtain ⟨hvdm, hjl, hju, hψη⟩ := hAdm
  have hAdm' : Adm W i Y n₀ r vdm ψ η j := ⟨hvdm, hjl, hju, fun a => ⟨(hψη a).1, (hψη a).2.1,
    (hψη a).2.2.1.of_le (by exact_mod_cast le_max_left r 2), (hψη a).2.2.2.1,
    fun k hk => (hψη a).2.2.2.2 k (hk.trans (le_max_left _ _))⟩⟩
  have hlX : Real.log (W.X i) = W.N * W.𝓛 i := by rw [TowerWithFamilies.X, Real.log_pow, TowerWithFamilies.𝓛]
  have hlX0 : 0 ≤ Real.log (W.X i) := Real.log_nonneg hX
  have hn1 : (1 : ℝ) ≤ (n₀ : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hj0 : (0 : ℝ) ≤ j := nonneg_of_mul_nonneg_right (le_trans (by positivity) hjl) (by positivity)
  have hjN : (j : ℝ) ≤ W.N * W.𝓛 i := by
    rw [← hlX]
    have := le_mul_of_one_le_left hj0 hn1
    linarith
  have hl : (1 : ℝ) ≤ (W.T i ^ e₃) ^ 4 := one_le_pow₀ (Real.one_le_rpow hT he₃0)
  obtain ⟨hint, hsum⟩ := hF i hiF vdm ψ η j hAdm' u u' 0 _ 0 g 0 hu hu' le_rfl (by rw [Consts.y]; positivity) hl hg
    (fun q => by simp) (by simp [sh, summable_zero])
  have hE : W.E₀ i (fun z => g z * Flat W c i vdm ψ η j e₂ e₃ e₄ u u' z) =
      W.mean i (fun z => g z * Flat W c i vdm ψ η j e₂ e₃ e₄ u u' z) 0 := by
    rw [(hpt _).2.2.1, (hpt _).2.2.2, compactMean_zero_eq_integral]
  rw [hE, hsum]
  set Cs := Cst B c W.N (hh B n₀) (σ W) (max Kb 0) (max K3 0) (max Ks 1) (max Kβ 1) (|KG|) Kη
  have hTe : W.T i ^ BracketExponent B c (hh B n₀) e₂ e₃ e₄ (max C' 0) ≤ (W.T i)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hT hexpo
  have hterm : ∀ k ∈ Finset.range (2 * c.A + 1), ∀ k' ∈ Finset.range (2 * c.A + 1),
      ‖(-1 : ℂ) ^ (k + k') / ((k.factorial : ℂ) * k'.factorial) *
        ∫ t, ArtinGalois.CoefficientwiseIntegralClaims.flatBracketTerm W c i vdm ψ η j 0 e₂ e₃ e₄ u u' g 0 k k' t‖ ≤ |Cs| * (W.T i)⁻¹ := by
    intro k hk k' hk'
    simp only [Finset.mem_range] at hk hk'
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
    · simp only [norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_mul, Complex.norm_natCast]
      exact div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast k.factorial_pos) (by exact_mod_cast k'.factorial_pos))
        (by positivity)
    · refine (term_bd x le_rfl he₂0 he₃0 vdm ψ η j (by exact_mod_cast hj0) hjN (fun a => ⟨(hψη a).1, (hψη a).2.1⟩)
        (fun a => ⟨(hψη a).2.2.1.of_le (by exact_mod_cast le_max_right r 2), (hψη a).2.2.2.1,
          fun l hl => (hψη a).2.2.2.2 l (hl.trans (le_max_right _ _))⟩)
        u u' hu hu' g o₀ (fun f => ⟨(hpt f).1, (hpt f).2.1, (hpt f).2.2.1⟩) hg hgn (by omega) (hint k k')).trans ?_
      exact mul_le_mul (le_abs_self _) hTe (Real.rpow_nonneg (by linarith) _) (abs_nonneg _)
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun k' hk' => hterm k hk k' hk'))).trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_eq_mul_inv]
  have : 0 ≤ (W.T i)⁻¹ := by positivity
  nlinarith
