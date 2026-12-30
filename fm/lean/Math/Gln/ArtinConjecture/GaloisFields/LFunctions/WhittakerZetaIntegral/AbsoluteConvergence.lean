import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerZetaIntegral.QuotientIntegralInvariance
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerSupport.IntegralMatrices
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.WhittakerZetaUnfolding
variable {x : LF} {n : ℕ}

theorem q_pos : (0 : ℝ) < (x.q : ℝ) := by have := q_gt_one (x := x); linarith

theorem norm_uniformizer_zpow (D : Ms x) (k : ℤ) : ‖((D.ϖ ^ k : x.Kˣ) : x.K)‖ = (x.q : ℝ) ^ (-k) := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, ArtinGaloisProofs.TorusConjugationUnipotent.norm_unif' D.unif, _root_.inv_zpow']

theorem phi_bound {D : Ms x} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (hEl : IsElementaryFunction D f m Φ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g : x.G n, ‖Φ g.val‖ ≤ B := by
  obtain ⟨C, hC⟩ := hEl.2.1.continuous.bounded_above_of_compact_support hEl.2.2.1
  refine ⟨max C 0, le_max_right _ _, fun g => ?_⟩
  by_cases h : Φ g.val = 0
  · rw [h, norm_zero]; exact le_max_right _ _
  obtain ⟨v, t, j, ht, hj, e⟩ := hEl.2.2.2.2 g h
  rw [e, hEl.2.2.2.1 v t j ht hj, norm_mul, norm_inv]
  have : ‖psiN D v‖ = 1 := by unfold psiN; exact Circle.norm_coe _
  rw [this, inv_one, one_mul]
  exact (hC t).trans (le_max_left _ _)

theorem phi_det (hn : 1 ≤ n) {D : Ms x} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (hEl : IsElementaryFunction D f m Φ) :
    ∃ T : ℝ, ∀ g : x.G n, Φ g.val ≠ 0 → ‖g.val.det‖ ≤ T := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : x.K)).1 hEl.2.2.1.isCompact.isBounded
  refine ⟨r, fun g h => ?_⟩
  obtain ⟨v, t, j, ht, hj, e⟩ := hEl.2.2.2.2 g h
  have hft : f t ≠ 0 := by
    intro h0; apply h; rw [e, hEl.2.2.2.1 v t j ht hj, h0, mul_zero]
  obtain ⟨jG, hjG, hmem⟩ := ArtinGaloisProofs.ElementaryZetaIntegral.exists_mem_congruence_of_inK hEl.1 hj
  have h2 : ‖jG.val.det‖ = 1 := (SymplecticTransfer.mem_integralGL_iff_norm_det.1 (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ m hmem)).2
  rw [e, det_mul, det_mul, det_unip, ArtinGaloisProofs.ElementaryZetaIntegral.det_firstDiagonal₂ hn, one_mul, norm_mul, ← hjG, h2, mul_one]
  have := hr (subset_tsupport f (Function.mem_support.2 hft))
  simpa using this

theorem wR_first_coordinate (hn : 1 ≤ n) (k : ℤ) : realModulusWeight (x := x) (ArtinGaloisProofs.ElementaryZetaIntegral.e1 n k) = (x.q : ℝ) ^ (((n : ℤ) - 1) * k) := by
  unfold realModulusWeight
  rw [Finset.prod_eq_single (⟨0, hn⟩ : Fin n)]
  · simp [ArtinGaloisProofs.ElementaryZetaIntegral.e1]
  · intro b _ hb
    have : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp [ArtinGaloisProofs.ElementaryZetaIntegral.e1, this]
  · simp

theorem sum_geom (N : ℕ) {K ρ : ℝ} (hK : 0 ≤ K) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∑' k : ℤ, (if -(N : ℤ) ≤ k then ENNReal.ofReal (K * ρ ^ k) else 0) ≠ ∞ := by
  have hinj : Function.Injective (fun j : ℕ => (j : ℤ) - N) := fun a b h => by simpa using h
  rw [← hinj.tsum_eq (f := fun k : ℤ => if -(N : ℤ) ≤ k then ENNReal.ofReal (K * ρ ^ k) else 0)]
  · have e : ∀ j : ℕ, (if -(N : ℤ) ≤ (j : ℤ) - N then ENNReal.ofReal (K * ρ ^ ((j : ℤ) - N)) else 0) =
        ENNReal.ofReal (K * ρ ^ (-(N : ℤ))) * ENNReal.ofReal ρ ^ j := by
      intro j
      rw [if_pos (by omega), ← ENNReal.ofReal_pow hρ0.le, ← ENNReal.ofReal_mul (mul_nonneg hK (zpow_nonneg hρ0.le _))]
      congr 1
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hρ0.ne']
      congr 2; ring
    simp only [e]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 (ENNReal.ofReal_lt_one.2 hρ1)).ne')
  · intro k hk
    have : -(N : ℤ) ≤ k := by
      by_contra h; exact hk (by simp [h])
    exact ⟨(k + N).toNat, by simp; omega⟩

theorem norm_det_coe_maximalCompact (kk : RamanujanSelberg.KO x.v n) : ‖kk.1.val.det‖ = 1 := by
  have : kk.1 ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) := by rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact kk.2
  exact (SymplecticTransfer.mem_integralGL_iff_norm_det.1 this).2

theorem point_bd (hn : 1 ≤ n) {D : Ms x} {W : x.G n → ℂ} {C : ℝ} {Mx : ℕ}
    (hMod : ∀ (g : x.G n) (R : ℝ), (∀ i j, ‖g.val i j‖ ≤ R) → (∀ i j, ‖g⁻¹.val i j‖ ≤ R) → ‖W g‖ ≤ C * R ^ Mx)
    {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (hEl : IsElementaryFunction D f m Φ) {B T : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ g : x.G n, ‖Φ g.val‖ ≤ B) (hT : ∀ g : x.G n, Φ g.val ≠ 0 → ‖g.val.det‖ ≤ T)
    {N : ℕ} (hN : T ≤ (x.q : ℝ) ^ N) (s : ℂ) (a : Fin n → ℤ) (kk : RamanujanSelberg.KO x.v n) (hne : Φ (diagonalPowerMulCompact D (a, kk)) ≠ 0) :
    a = ArtinGaloisProofs.ElementaryZetaIntegral.e1 n (a ⟨0, hn⟩) ∧ -(N : ℤ) ≤ a ⟨0, hn⟩ ∧
      realModulusWeight (x := x) a * ‖ev (fun g => W g * (‖g.val.det‖ : ℂ) ^ (s + ((n : ℂ) - 1) / 2) * Φ g.val) (diagonalPowerMulCompact D (a, kk))‖ ≤
        max C 0 * B * (x.q : ℝ) ^ ((2 * Mx * N : ℕ) : ℝ) *
          ((x.q : ℝ) ^ ((n : ℝ) - 1 + Mx - (s + ((n : ℂ) - 1) / 2).re)) ^ (a ⟨0, hn⟩) := by
  have hq := q_gt_one (x := x)
  have hq0 := q_pos (x := x)
  set k := a ⟨0, hn⟩ with hk
  set u : Fin n → x.Kˣ := fun i => D.ϖ ^ a i with hu
  set g : x.G n := ArtinGaloisProofs.ElementaryZetaIntegral.diagonalUnits u * kk.1 with hgdef
  have hg : diagonalPowerMulCompact D (a, kk) = g.val := by rw [hgdef, Units.val_mul]; rfl
  have hΦ : Φ g.val ≠ 0 := hg ▸ hne
  have ha := ArtinGaloisProofs.ElementaryZetaIntegral.supp_e hEl a kk.1 kk.2 hne
  have hae : a = ArtinGaloisProofs.ElementaryZetaIntegral.e1 n k := by
    funext i
    by_cases hi : i.val = 0
    · have : i = ⟨0, hn⟩ := Fin.ext hi
      rw [this]; simp [ArtinGaloisProofs.ElementaryZetaIntegral.e1, hk]
    · simp [ArtinGaloisProofs.ElementaryZetaIntegral.e1, hi, ha i hi]
  have hai : ∀ i, a i = k ∨ a i = 0 := fun i => by
    by_cases hi : i.val = 0
    · left; rw [hk]; congr 1; exact Fin.ext hi
    · right; exact ha i hi
  have hnu : ∀ i, ‖((u i : x.Kˣ) : x.K)‖ = (x.q : ℝ) ^ (-(a i)) := fun i => norm_uniformizer_zpow D (a i)
  have hdet : ‖g.val.det‖ = (x.q : ℝ) ^ (-k) := by
    rw [hgdef, Units.val_mul, det_mul, norm_mul, norm_det_coe_maximalCompact, mul_one]
    show ‖(diagonal fun i => ((u i : x.Kˣ) : x.K)).det‖ = _
    rw [det_diagonal, norm_prod]
    simp only [hnu]
    rw [Finset.prod_eq_single (⟨0, hn⟩ : Fin n)]
    · intro b _ hb
      have : b.val ≠ 0 := fun h => hb (Fin.ext h)
      rw [ha b this, neg_zero, zpow_zero]
    · simp
  have hkN : -(N : ℤ) ≤ k := by
    have h1 : (x.q : ℝ) ^ (-k) ≤ (x.q : ℝ) ^ (N : ℤ) := by
      rw [← hdet, zpow_natCast]; exact (hT g hΦ).trans hN
    have := (zpow_le_zpow_iff_right₀ hq).1 h1
    omega
  refine ⟨hae, hkN, ?_⟩
  have hR1 : (1 : ℝ) ≤ (x.q : ℝ) ^ |k| := one_le_zpow₀ hq.le (abs_nonneg k)
  have hui : ∀ i, ‖((u i : x.Kˣ) : x.K)‖ ≤ (x.q : ℝ) ^ |k| := fun i => by
    rw [hnu]
    refine zpow_le_zpow_right₀ hq.le ?_
    rcases hai i with h | h
    · rw [h]; exact neg_le_abs k
    · rw [h]; simp
  have huinv : ∀ i, ‖(((u i)⁻¹ : x.Kˣ) : x.K)‖ ≤ (x.q : ℝ) ^ |k| := fun i => by
    rw [Units.val_inv_eq_inv_val, norm_inv, hnu, _root_.zpow_neg, inv_inv]
    refine zpow_le_zpow_right₀ hq.le ?_
    rcases hai i with h | h
    · rw [h]; exact le_abs_self k
    · rw [h]; simp
  have hk1 : ∀ i j, ‖kk.1.val i j‖ ≤ 1 := ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup.norm_le_of_mem_maximalCompact₂ kk.2
  have hk2 : ∀ i j, ‖(kk.1⁻¹).val i j‖ ≤ 1 := ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup.norm_le_of_mem_maximalCompact₂ (inv_mem kk.2)
  have hE1 : ∀ i j, ‖g.val i j‖ ≤ (x.q : ℝ) ^ |k| := by
    intro i j
    rw [hgdef, Units.val_mul]
    show ‖((diagonal fun i => ((u i : x.Kˣ) : x.K)) * kk.1.val) i j‖ ≤ _
    rw [diagonal_mul, norm_mul]
    calc ‖((u i : x.Kˣ) : x.K)‖ * ‖kk.1.val i j‖ ≤ (x.q : ℝ) ^ |k| * 1 :=
          mul_le_mul (hui i) (hk1 i j) (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  have hE2 : ∀ i j, ‖g⁻¹.val i j‖ ≤ (x.q : ℝ) ^ |k| := by
    intro i j
    rw [hgdef, _root_.mul_inv_rev, Units.val_mul, ArtinGaloisProofs.ElementaryZetaIntegral.diagonalUnits_inv_val, mul_diagonal, norm_mul]
    calc ‖(kk.1⁻¹).val i j‖ * ‖(((u j)⁻¹ : x.Kˣ) : x.K)‖ ≤ 1 * (x.q : ℝ) ^ |k| :=
          mul_le_mul (hk2 i j) (huinv j) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hWb : ‖W g‖ ≤ max C 0 * ((x.q : ℝ) ^ |k|) ^ Mx :=
    (hMod g _ hE1 hE2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by positivity) _))
  set σr := (s + ((n : ℂ) - 1) / 2).re with hσr
  have hdpos : (0 : ℝ) < ‖g.val.det‖ := by rw [hdet]; positivity
  rw [hg, ev_val_eq_apply, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hdpos, hdet, hae, wR_first_coordinate hn]
  have hc0 : 0 ≤ max C 0 := le_max_right _ _
  have hz : ∀ z : ℤ, (x.q : ℝ) ^ z = (x.q : ℝ) ^ (z : ℝ) := fun z => (Real.rpow_intCast _ z).symm
  calc (x.q : ℝ) ^ (((n : ℤ) - 1) * k) * (‖W g‖ * ((x.q : ℝ) ^ (-k)) ^ σr * ‖Φ g.val‖)
      ≤ (x.q : ℝ) ^ (((n : ℤ) - 1) * k) * (max C 0 * ((x.q : ℝ) ^ |k|) ^ Mx * ((x.q : ℝ) ^ (-k)) ^ σr * B) := by
        refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg hq0.le _)
        refine mul_le_mul (mul_le_mul_of_nonneg_right hWb (Real.rpow_nonneg (zpow_nonneg hq0.le _) _)) (hB g)
          (norm_nonneg _) ?_
        exact mul_nonneg (mul_nonneg hc0 (pow_nonneg (by positivity) _)) (Real.rpow_nonneg (zpow_nonneg hq0.le _) _)
    _ = max C 0 * B * (x.q : ℝ) ^ ((((n : ℤ) - 1) * k : ℤ) + ((|k| * Mx : ℤ) : ℝ) + (-k : ℤ) * σr) := by
        rw [← zpow_natCast, ← _root_.zpow_mul, hz, hz, hz (-k), ← Real.rpow_mul hq0.le, Real.rpow_add hq0, Real.rpow_add hq0]
        ring
    _ ≤ max C 0 * B * (x.q : ℝ) ^ (((2 * Mx * N : ℕ) : ℝ) + ((n : ℝ) - 1 + Mx - σr) * k) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq.le ?_) (mul_nonneg hc0 hB0)
        · have h1 : ((|k| * Mx : ℤ) : ℝ) ≤ (k : ℝ) * Mx + 2 * Mx * N := by
            have : (|k| : ℤ) ≤ k + 2 * N := by
              rcases abs_cases k with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
            have h2 : ((|k| * Mx : ℤ) : ℝ) ≤ ((k + 2 * N) * Mx : ℤ) := by
              exact_mod_cast Int.mul_le_mul_of_nonneg_right this (by positivity)
            refine h2.trans (le_of_eq ?_)
            push_cast; ring
          push_cast at h1 ⊢
          linear_combination h1
    _ = max C 0 * B * (x.q : ℝ) ^ ((2 * Mx * N : ℕ) : ℝ) *
          ((x.q : ℝ) ^ ((n : ℝ) - 1 + Mx - σr)) ^ k := by
        rw [Real.rpow_add hq0, ← Real.rpow_intCast ((x.q : ℝ) ^ ((n : ℝ) - 1 + Mx - σr)) k,
          ← Real.rpow_mul hq0.le]
        ring

theorem exists_lintegral_zetaIntegrand_ne_top (hG : GrW) (hn : 2 ≤ n) {σ : Irr x n} {D : Ms x} {W : x.G n → ℂ} (hW : W ∈ σ.Wh D.ψ)
    {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (hEl : IsElementaryFunction D f m Φ) :
    ∃ c : ℝ, ∀ s : ℂ, c < s.re → iwasawaLintegral D (fun M =>
      ‖ev (fun g => W g * (‖g.val.det‖ : ℂ) ^ (s + ((n : ℂ) - 1) / 2) * Φ g.val) M‖ₑ) ≠ ∞ := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨C, Mx, hMod⟩ := hG x n σ D (by omega) W hW
  obtain ⟨B, hB0, hB⟩ := phi_bound hEl
  obtain ⟨T, hT⟩ := phi_det hn1 hEl
  obtain ⟨N, hN⟩ : ∃ N : ℕ, T ≤ (x.q : ℝ) ^ N := (pow_unbounded_of_one_lt T q_gt_one).imp fun _ h => h.le
  refine ⟨(Mx : ℝ) + n, fun s hs => ?_⟩
  set ε : ℝ := (n : ℝ) - 1 + Mx - (s + ((n : ℂ) - 1) / 2).re with hεdef
  have hε : ε < 0 := by
    have : (s + ((n : ℂ) - 1) / 2).re = s.re + ((n : ℝ) - 1) / 2 := by simp
    rw [hεdef, this]; linarith
  set ρ : ℝ := (x.q : ℝ) ^ ε with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos q_pos _
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg q_gt_one hε
  have hc0 : 0 ≤ max C 0 := le_max_right _ _
  set K : ℝ := max C 0 * B * (x.q : ℝ) ^ ((2 * Mx * N : ℕ) : ℝ) with hKdef
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hc0 hB0) (Real.rpow_nonneg q_pos.le _)
  set F : x.G n → ℂ := fun g => W g * (‖g.val.det‖ : ℂ) ^ (s + ((n : ℂ) - 1) / 2) * Φ g.val with hF
  set γ : (Fin n → ℤ) → ℝ≥0∞ := fun a => if a = ArtinGaloisProofs.ElementaryZetaIntegral.e1 n (a ⟨0, hn1⟩) ∧ -(N : ℤ) ≤ a ⟨0, hn1⟩ then
    ENNReal.ofReal (K * ρ ^ (a ⟨0, hn1⟩)) else 0 with hγ
  have hpt : ∀ a kk, ENNReal.ofReal (realModulusWeight (x := x) a) * ‖ev F (diagonalPowerMulCompact D (a, kk))‖ₑ ≤ γ a := by
    intro a kk
    by_cases hΦ : Φ (diagonalPowerMulCompact D (a, kk)) = 0
    · have e : ev F (diagonalPowerMulCompact D (a, kk)) = 0 := by
        have hg : diagonalPowerMulCompact D (a, kk) = (ArtinGaloisProofs.ElementaryZetaIntegral.diagonalUnits (fun i => D.ϖ ^ a i) * kk.1).val := by rw [Units.val_mul]; rfl
        rw [hg, ev_val_eq_apply]; simp only [hF]; rw [← hg, hΦ, mul_zero]
      rw [e, enorm_zero, mul_zero]; exact bot_le
    · obtain ⟨h1, h2, h3⟩ := point_bd hn1 hMod hEl hB0 hB hT hN s a kk hΦ
      simp only [hγ]
      rw [if_pos ⟨h1, h2⟩, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_mul (wR_nonneg_weight a)]
      exact ENNReal.ofReal_le_ofReal h3
  have := D.haarK n
  have hV : D.dk n Set.univ ≠ ∞ := measure_ne_top _ _
  have hsum : ∑' a, γ a ≠ ∞ := by
    rw [← Function.Injective.tsum_eq (ArtinGaloisProofs.ElementaryZetaIntegral.e1_inj hn1)]
    · have e : ∀ k : ℤ, γ (ArtinGaloisProofs.ElementaryZetaIntegral.e1 n k) = if -(N : ℤ) ≤ k then ENNReal.ofReal (K * ρ ^ k) else 0 := by
        intro k
        have h0 : ArtinGaloisProofs.ElementaryZetaIntegral.e1 n k ⟨0, hn1⟩ = k := by simp [ArtinGaloisProofs.ElementaryZetaIntegral.e1]
        simp only [hγ, h0, true_and]
      simp only [e]
      exact sum_geom N hK hρ0 hρ1
    · intro a ha
      by_contra h
      apply ha
      simp only [hγ]
      rw [if_neg]
      rintro ⟨h1, -⟩
      exact h ⟨_, h1.symm⟩
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hsum hV) ?_
  calc iwasawaLintegral D (fun M => ‖ev F M‖ₑ)
      = ∑' a, ENNReal.ofReal (realModulusWeight (x := x) a) * ∫⁻ kk, ‖ev F (diagonalPowerMulCompact D (a, kk))‖ₑ ∂D.dk n := rfl
    _ = ∑' a, ∫⁻ kk, ENNReal.ofReal (realModulusWeight (x := x) a) * ‖ev F (diagonalPowerMulCompact D (a, kk))‖ₑ ∂D.dk n := by
        congr 1; funext a; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∑' a, ∫⁻ _kk : RamanujanSelberg.KO x.v n, γ a ∂D.dk n :=
        ENNReal.tsum_le_tsum fun a => lintegral_mono fun kk => hpt a kk
    _ = (∑' a, γ a) * D.dk n Set.univ := by
        simp only [lintegral_const]; exact ENNReal.tsum_mul_right

end ArtinGaloisProofs.WhittakerZetaUnfolding
