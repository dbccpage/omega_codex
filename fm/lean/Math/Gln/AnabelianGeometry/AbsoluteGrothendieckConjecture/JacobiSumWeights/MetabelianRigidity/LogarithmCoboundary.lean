import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.JacobiSumWeights.MetabelianRigidity.NormsNearOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.JacobiSumWeights.MetabelianRigidity.TorsionPointCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.JacobiSumWeights.MetabelianRigidity.EvaluationIntegral
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.Main

namespace AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem norm_torsion_sub_one_lt_one {ξ : ℂ_[p]} {m : ℕ} (h : ξ ^ (p ^ m) = 1) : ‖ξ - 1‖ < 1 := by
  obtain ⟨h1, h2⟩ := norm_sub_one_pow_le_inv_p_of_root_of_unity h
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rcases h1.lt_or_eq with hl | he
  · exact hl
  · rw [he, one_pow] at h2
    exact absurd h2 (not_le.2 (inv_lt_one_of_one_lt₀ hp1))

theorem nn_disc (he : torsionPointEvalInvariance p) {m : ℕ} {ξ : Fin 2 → ℂ_[p]}
    (hξ : ∀ i, ξ i ^ (p ^ m) = 1) {D : TameKummerData.G5Data (padicIntPowerSeriesTwo p)}
    (hD0 : (D.T0 : padicIntPowerSeriesTwo p) = 1 + MvPowerSeries.X 0)
    (hD1 : (D.T1 : padicIntPowerSeriesTwo p) = 1 + MvPowerSeries.X 1) {r : padicIntPowerSeriesTwo p} (hr : D.NN r) :
    ‖shiftedEval p ξ r ^ (p ^ m) - 1‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨hsub, hmul, -, -⟩ := he m ξ hξ
  obtain ⟨s, rfl⟩ := hr
  have hr0 := norm_sub_one_pow_le_inv_p_of_root_of_unity (hξ 0)
  have hr1 := norm_sub_one_pow_le_inv_p_of_root_of_unity (hξ 1)
  have hlt : ∀ i, ‖ξ i - 1‖ < 1 := fun i => norm_torsion_sub_one_lt_one (hξ i)
  have he0 : D.e0 = MvPowerSeries.X 0 := by simp [TameKummerData.G5Data.e0, hD0]
  have he1 : D.e1 = MvPowerSeries.X 1 := by simp [TameKummerData.G5Data.e1, hD1]
  have h1 : shiftedEval p ξ (1 + D.e0 * D.e1 * D.e2 * s) - 1 =
      (ξ 0 - 1) * (ξ 1 - 1) * shiftedEval p ξ D.e2 * shiftedEval p ξ s := by
    have a := hsub (1 + D.e0 * D.e1 * D.e2 * s) 1
    rw [add_sub_cancel_left, shiftedEval_one] at a
    rw [← a, hmul, hmul, hmul, he0, he1, shiftedEval_X, shiftedEval_X]
  have hb : ‖shiftedEval p ξ (1 + D.e0 * D.e1 * D.e2 * s) - 1‖ ≤ ‖ξ 0 - 1‖ := by
    rw [h1, norm_mul, norm_mul, norm_mul]
    have a1 := e_norm_le hlt D.e2
    have a2 := e_norm_le hlt s
    calc ‖ξ 0 - 1‖ * ‖ξ 1 - 1‖ * ‖shiftedEval p ξ D.e2‖ * ‖shiftedEval p ξ s‖ ≤
        ‖ξ 0 - 1‖ * 1 * 1 * 1 := by gcongr; exact hr1.1
      _ = ‖ξ 0 - 1‖ := by ring
  exact pow_disc m (hb.trans hr0.1)
    ((pow_le_pow_left₀ (norm_nonneg _) hb _).trans hr0.2)

theorem cyclotomicCharPow_ne_zero (σ : padicInertiaSubgroup p) (w : ℤ) : cyclotomicCharPow p σ w ≠ 0 := by
  intro h0
  have h := congrArg norm h0
  rw [AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_rankOneBaseCp_coe, norm_zero] at h
  exact Units.ne_zero _ (norm_eq_zero.1 h)

theorem log_value_pow_coboundary_off_walls (hd : lineWeightUnique p) (he : torsionPointEvalInvariance p)
    (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (x y : F)
    (ρ ρ' : H0 →* MulAut F) (ζ : ℕ → ℂ_[p]) (h : ℤ_[p]ˣ) (D : TameKummerData.G5Data (padicIntPowerSeriesTwo p))
    (μ : H0 → padicIntPowerSeriesTwo p)
    (hp : p ≠ 2) (hH : isMarkedHodgeTateFreeProPAction p H0 F x y ρ) (hH' : isMarkedHodgeTateFreeProPAction p H0 F x y ρ') (hζ : isCompatiblePrimitiveRootSystem₂ p ζ)
    (hA : hasJacobiSumWeights p ρ x y ζ h) (hA' : hasJacobiSumWeights p ρ' x y ζ h)
    (hD0 : (D.T0 : padicIntPowerSeriesTwo p) = 1 + MvPowerSeries.X 0)
    (hD1 : (D.T1 : padicIntPowerSeriesTwo p) = 1 + MvPowerSeries.X 1)
    (hNN : ∀ σ, D.NN (μ σ)) (hrel : lineFactorCocycleRelation p x y ρ ρ' μ)
    (m : ℕ) (ξ : Fin 2 → ℂ_[p]) (hξ : ∀ i, ξ i ^ (p ^ m) = 1)
    (h0 : ξ 0 ≠ 1) (h1 : ξ 1 ≠ 1) (h2 : ξ 0 * ξ 1 ≠ 1) :
    ∃ Z : Subgroup (padicInertiaSubgroup p), IsOpen (Z : Set (padicInertiaSubgroup p)) ∧ Z ≤ H0 ∧ ∃ v : ℂ_[p],
      ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ Z →
        padicLogLimit p (shiftedEval p ξ (μ σ) ^ (p ^ m)) = (σ : padicInertiaSubgroup p) • v - v := by
  obtain ⟨ψ, hloc, hpow, hxi⟩ := c_char hH.2.1 m ξ hξ
  have hv0 : ((ψ (toTopSubgroup x) : ℂ_[p]ˣ) : ℂ_[p]) = ξ 0 := by rw [← hxi]; rfl
  have hv1 : ((ψ (toTopSubgroup y) : ℂ_[p]ˣ) : ℂ_[p]) = ξ 1 := by rw [← hxi]; rfl
  have hv2 : ((ψ (toTopSubgroup ((x * y)⁻¹)) : ℂ_[p]ˣ) : ℂ_[p]) = (ξ 0 * ξ 1)⁻¹ := by
    have e : toTopSubgroup ((x * y)⁻¹) = (toTopSubgroup x * toTopSubgroup y)⁻¹ := rfl
    rw [e, map_inv, map_mul, Units.val_inv_eq_inv_val, Units.val_mul, hv0, hv1]
  have hch : IsPPowerOrderChar p ⊤ ψ := ⟨hloc, m, hpow⟩
  have hoff : isOffWalls p x y ψ := by
    intro i
    fin_cases i
    · show ψ (toTopSubgroup x) ≠ 1
      intro hh; apply h0; rw [← hv0, hh, Units.val_one]
    · show ψ (toTopSubgroup y) ≠ 1
      intro hh; apply h1; rw [← hv1, hh, Units.val_one]
    · show ψ (toTopSubgroup ((x * y)⁻¹)) ≠ 1
      intro hh; apply h2
      rw [hh, Units.val_one] at hv2
      exact inv_eq_one.1 hv2.symm
  have hne : ψ ≠ 1 := fun hh => hoff 0 (by rw [hh]; rfl)
  obtain ⟨⟨φ, H, c, hL⟩, -, -⟩ := exists_line_log_coboundary p H0 F x y ρ hH hp ψ hch hne
  obtain ⟨⟨φ', H', c', hL'⟩, -, -⟩ := exists_line_log_coboundary p H0 F x y ρ' hH' hp ψ hch hne
  obtain ⟨e, he1, G0, hG0o, hgalLeGal, hG0⟩ := hrel ψ hch hoff φ H c φ' H' c' hL hL'
  obtain ⟨w, hW, G1, galoisSubgroup_isOpen, -, l, hl0, hl⟩ := lineFactor_mul_eq_chi_pow_weight p H0 F x y ρ hH hp ψ hch hne φ H c hL
  obtain ⟨w', hW', G2, hG2o, -, l', hl0', hl'⟩ :=
    lineFactor_mul_eq_chi_pow_weight p H0 F x y ρ' hH' hp ψ hch hne φ' H' c' hL'
  obtain ⟨a, ha0, hav⟩ := exists_cusp_character_eq_zeta_pow hζ m ψ hpow hoff
  have hww : w = w' :=
    (hd H0 F x y ρ ψ hp hH hch hne w _ hW (hA m ψ a hloc hpow ha0 hav)).trans
      (hd H0 F x y ρ' ψ hp hH' hch hne w' _ hW' (hA' m ψ a hloc hpow ha0 hav)).symm
  subst hww
  set N := p ^ m with hN
  set q := l / l' with hq
  have hq0 : q ^ N ≠ 0 := pow_ne_zero _ (div_ne_zero hl0 hl0')
  obtain ⟨b0, St, hb0, hSto, hStfix, hbd⟩ := exists_open_stabilizer_norm_div_sub_one_le (q ^ N) hq0
  set u := q ^ N / b0 with hu
  refine ⟨G0 ⊓ G1 ⊓ G2 ⊓ St, ((hG0o.inter galoisSubgroup_isOpen).inter hG2o).inter hSto, ?_,
    (e : ℂ_[p]) * padicLogLimit p u, ?_⟩
  · exact inf_le_left.trans (inf_le_left.trans (inf_le_left.trans
      (hgalLeGal.trans (inf_le_left.trans hL.2.2.2.2.2.1))))
  intro σ hσ
  obtain ⟨⟨⟨hσ0, hσ1⟩, hσ2⟩, hσ3⟩ := hσ
  obtain ⟨ω, ⟨n, hn⟩, hc⟩ := hG0 σ hσ0
  rw [hxi] at hc
  have hcl := hl σ hσ1
  have hcl' := hl' σ hσ2
  set f := shiftedEval p ξ (μ σ) with hf
  set A := cyclotomicCharPow p (σ : padicInertiaSubgroup p) w with hA0
  have hAne : A ≠ 0 := cyclotomicCharPow_ne_zero _ _
  have hsl' : (σ : padicInertiaSubgroup p) • l' ≠ 0 := by
    intro h0'
    apply hl0'
    rw [← norm_eq_zero, ← norm_inertia_smul_padicComplex (σ : padicInertiaSubgroup p) l', h0', norm_zero]
  have key : A * (ω * f ^ e * (l * (σ : padicInertiaSubgroup p) • l')) = A * ((σ : padicInertiaSubgroup p) • l * l') := by
    linear_combination l' * hcl - ω * f ^ e * l * hcl' - l * l' * hc
  have key' := mul_left_cancel₀ hAne key
  have hrat : ω * f ^ e = (σ : padicInertiaSubgroup p) • q / q := by
    rw [hq, div_eq_mul_inv l l', inertia_smul_mul_padicComplex, AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.bd_smul_inv]
    field_simp
    linear_combination key'
  have hcomm : (f ^ e) ^ N = (f ^ N) ^ e := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast f N, ← zpow_mul, mul_comm]
  have hratN : ω ^ N * (f ^ N) ^ e = (σ : padicInertiaSubgroup p) • (q ^ N) / q ^ N := by
    rw [← hcomm, ← mul_pow, hrat, div_pow, inertia_smul_pow_padicComplex]
  have hQu : (σ : padicInertiaSubgroup p) • (q ^ N) / q ^ N = (σ : padicInertiaSubgroup p) • u / u := by
    have hQ : q ^ N = u * b0 := by rw [hu, div_mul_cancel₀ _ hb0]
    rw [hQ, inertia_smul_mul_padicComplex, hStfix σ hσ3, mul_div_mul_right _ _ hb0]
  obtain ⟨htd, hlgt⟩ := padicLogLimit_smul_div hp (σ : padicInertiaSubgroup p) hbd
  have hgd := nn_disc he hξ hD0 hD1 (hNN σ)
  have hωN : ∃ k : ℕ, (ω ^ N) ^ (p ^ k) = 1 :=
    ⟨n, by rw [← pow_mul, mul_comm, pow_mul, hn, one_pow]⟩
  rw [padicLogLimit_eq_sign_mul_key hp he1 hωN hgd htd (hratN.trans hQu), hlgt]
  have hse : (σ : padicInertiaSubgroup p) • ((e : ℤ) : ℂ_[p]) = (e : ℂ_[p]) := by
    rcases he1 with rfl | rfl
    · simp [inertia_smul_one_padicComplex]
    · simp [inertia_smul_neg_padicComplex, inertia_smul_one_padicComplex]
  rw [inertia_smul_mul_padicComplex, hse]
  ring

end

end AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B
