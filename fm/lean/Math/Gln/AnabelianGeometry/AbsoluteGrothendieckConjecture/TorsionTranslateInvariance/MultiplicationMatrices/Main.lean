import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.MultiplicationMatrices.Lemmas

namespace AbsoluteGrothendieck.W72.Mult
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

theorem mult_main (p : ℕ) [Fact p.Prime] : MultiplicationMatrixReduction p := by
  intro hF _ CC _ _ _ _ _ io h β0 hio hL0 r n ξ hr hra hS f hf ε hε
  obtain ⟨-, -, hind, hes, -⟩ := hF CC io h β0 hio hL0
  have hp := norm_natCast_prime_of_isometry hio
  have hom := generation_expConvergenceRadius_pos p
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  choose c hc using hS.1
  obtain ⟨π, hπ⟩ : ∃ π : Fin h → Fin n → Fin n, ∀ i b, π i b = c (Pi.single i 1 + ξ b) :=
    ⟨_, fun _ _ => rfl⟩
  have hb0 : ∀ i b, r * ‖β0 (translateSubRepresentative ξ π i b)‖ < expConvergenceRadius p := fun i b => by
    rw [translateSubRepresentative, lin_apply_sub hL0, hπ]; exact hc _
  set K : ℝ := ∑ i, ‖β0 (Pi.single i 1)‖ with hKdef
  have hK : ∀ i, ‖β0 (Pi.single i 1)‖ ≤ K := fun i =>
    Finset.single_le_sum (f := fun j => ‖β0 (Pi.single j 1)‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun j _ => norm_nonneg _
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one (show 0 < expConvergenceRadius p / p / (r * (K + 1)) by positivity)
    (inv_lt_one_of_one_lt₀ hp1)
  have hl' : ((p : ℝ)⁻¹) ^ l * (r * (K + 1)) ≤ expConvergenceRadius p / p :=
    ((lt_div_iff₀ (by positivity)).1 hl).le
  obtain ⟨R, hR, hR0, hR1, hRq⟩ := exists_admissibleRadius_inv_le_pow p (p ^ l)
  have hT : Tendsto (fun I : Fin h →₀ ℕ => ‖MvPowerSeries.coeff I f‖ * I.prod (fun _ e => R ^ e))
      cofinite (𝓝 0) := hf R hR
  set cf : (Fin h →₀ ℕ) → CC := fun I => io (MvPowerSeries.coeff I f) with hcf
  set B : (Fin h →₀ ℕ) → ℝ := fun I => ∏ i, ((p : ℝ) * R ^ (I i)) with hB
  have hTB : Tendsto (fun I => ‖cf I‖ * B I) cofinite (𝓝 0) := by
    have e : ∀ I : Fin h →₀ ℕ, (p : ℝ) ^ h * (‖MvPowerSeries.coeff I f‖ * I.prod (fun _ e => R ^ e)) =
        ‖cf I‖ * B I := fun I => by
      show _ = ‖io (MvPowerSeries.coeff I f)‖ * ∏ i, ((p : ℝ) * R ^ (I i))
      rw [hio, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      ring
    have := hT.const_mul ((p : ℝ) ^ h)
    rw [mul_zero] at this
    exact this.congr e
  have hfin : {I | ¬ ‖cf I‖ * B I ≤ ε}.Finite := by
    have := hTB.eventually (Iic_mem_nhds hε)
    simpa [Filter.eventually_cofinite] using this
  set Fs : ℝ := ∑ I ∈ hfin.toFinset, ‖cf I‖ + 1 with hFs
  have hFs0 : 0 < Fs := by have := Finset.sum_nonneg fun I (_ : I ∈ hfin.toFinset) => norm_nonneg (cf I); linarith
  set δ : ℝ := ε / Fs with hδdef
  have hδ0 : 0 < δ := div_pos hε hFs0
  have hδS : ∀ I ∈ hfin.toFinset, ‖cf I‖ * δ ≤ ε := fun I hI => by
    have h1 : ‖cf I‖ ≤ Fs := by
      have := Finset.single_le_sum (f := fun J => ‖cf J‖) (fun J _ => norm_nonneg _) hI
      linarith
    calc ‖cf I‖ * δ ≤ Fs * δ := mul_le_mul_of_nonneg_right h1 hδ0.le
      _ = ε := by rw [hδdef]; field_simp
  set η : ℝ := min 1 (min (expConvergenceRadius p / (2 * r)) (δ * expConvergenceRadius p / r)) with hηdef
  have hη0 : 0 < η := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηa : r * η ≤ expConvergenceRadius p / 2 := by
    calc r * η ≤ r * (expConvergenceRadius p / (2 * r)) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hr.le
      _ = expConvergenceRadius p / 2 := by field_simp
  have hηb : r * η ≤ δ * expConvergenceRadius p := by
    calc r * η ≤ r * (δ * expConvergenceRadius p / r) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hr.le
      _ = δ * expConvergenceRadius p := by field_simp
  refine ⟨η, hη0, fun β1 hL1 hη => ?_⟩
  have hγ := norm_lin_sub_le_of_single hio hL0 hL1 hη0.le hη
  have hγr : ∀ a, r * ‖β1 a - β0 a‖ ≤ expConvergenceRadius p / 2 := fun a =>
    (mul_le_mul_of_nonneg_left (hγ a) hr.le).trans hηa
  have hb1 : ∀ i b, r * ‖β1 (translateSubRepresentative ξ π i b)‖ < expConvergenceRadius p := fun i b => by
    have := IsUltrametricDist.norm_add_le_max (β0 (translateSubRepresentative ξ π i b)) (β1 (translateSubRepresentative ξ π i b) - β0 (translateSubRepresentative ξ π i b))
    rw [add_sub_cancel] at this
    calc r * ‖β1 (translateSubRepresentative ξ π i b)‖ ≤ r * max ‖β0 (translateSubRepresentative ξ π i b)‖ ‖β1 (translateSubRepresentative ξ π i b) - β0 (translateSubRepresentative ξ π i b)‖ :=
          mul_le_mul_of_nonneg_left this hr.le
      _ = max (r * ‖β0 (translateSubRepresentative ξ π i b)‖) (r * ‖β1 (translateSubRepresentative ξ π i b) - β0 (translateSubRepresentative ξ π i b)‖) :=
          mul_max_of_nonneg _ _ hr.le
      _ < expConvergenceRadius p := max_lt (hb0 i b) ((hγr _).trans_lt (half_lt_self hom))
  have hsep1 : ∀ i j, i ≠ j → expConvergenceRadius p < r * ‖β1 (ξ i) - β1 (ξ j)‖ := fun i j hij => by
    have h0 := hS.2 i j hij
    have e : β1 (ξ i) - β1 (ξ j) = (β0 (ξ i) - β0 (ξ j)) + (β1 (ξ i - ξ j) - β0 (ξ i - ξ j)) := by
      rw [lin_apply_sub hL0, lin_apply_sub hL1]; ring
    have hlt : ‖β1 (ξ i - ξ j) - β0 (ξ i - ξ j)‖ < ‖β0 (ξ i) - β0 (ξ j)‖ := by
      have := (hγr (ξ i - ξ j)).trans_lt ((half_lt_self hom).trans h0)
      exact lt_of_mul_lt_mul_left this hr.le
    rw [e]
    exact h0.trans_le (mul_le_mul_of_nonneg_left (norm_le_norm_add_of_lt hlt) hr.le)
  have hes' : ∀ y : CC, r * ‖y‖ < expConvergenceRadius p → Conv r (es y) := fun y hy => hes r y hr hy
  have hind0 : ∀ g : Fin n → PowerSeries CC, (∀ i, Conv r (g i)) → ∑ i, es (β0 (ξ i)) * g i = 0 → g = 0 :=
    fun g hg h0 => hind r n (fun a => β0 (ξ a)) g hr hra hg hS.2 h0
  have hind1 : ∀ g : Fin n → PowerSeries CC, (∀ i, Conv r (g i)) → ∑ i, es (β1 (ξ i)) * g i = 0 → g = 0 :=
    fun g hg h0 => hind r n (fun a => β1 (ξ a)) g hr hra hg hsep1 h0
  have hyg : ∀ β : (Fin h → ℤ_[p]) → CC, (∀ i, ‖β (Pi.single i 1)‖ ≤ K + 1) →
      ∀ i, r * ‖((p ^ l : ℕ) : CC) * β (Pi.single i 1)‖ ≤ expConvergenceRadius p / p := fun β hβ i => by
    rw [norm_mul, Nat.cast_pow, norm_pow, hp]
    calc r * (((p : ℝ)⁻¹) ^ l * ‖β (Pi.single i 1)‖) = ((p : ℝ)⁻¹) ^ l * (r * ‖β (Pi.single i 1)‖) := by ring
      _ ≤ ((p : ℝ)⁻¹) ^ l * (r * (K + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hβ i) hr.le) (by positivity)
      _ ≤ _ := hl'
  have hy0 := hyg β0 fun i => (hK i).trans (by linarith)
  have hy1 := hyg β1 fun i => by
    have := norm_le_insert' (β1 (Pi.single i 1)) (β0 (Pi.single i 1))
    linarith [hK i, hη i]
  have hone0 := monomialMulMatrix_spec hp hr hes' (lin_apply_add hL0) hind0 hb0 hR0 hR1 hRq hy0
  have hone1 := monomialMulMatrix_spec hp hr hes' (lin_apply_add hL1) hind1 hb1 hR0 hR1 hRq hy1
  set D : (Fin h →₀ ℕ) → ℝ := fun I => if I ∈ hfin.toFinset then δ else B I with hD
  have hDb : ∀ I, MatrixGaussNormLe r (D I) (monomialMulMatrix ξ π β1 I - monomialMulMatrix ξ π β0 I) := fun I => by
    by_cases hI : I ∈ hfin.toFinset
    · simp only [hD, if_pos hI]
      refine monomialMulMatrix_sub_bound hp hr (fun i b => (hb0 i b).le) (fun i b => (hb1 i b).le)
        (fun i b => (hγr _).trans (half_le_self hom.le)) (fun i b => ?_) hδ0.le I
      rw [div_le_iff₀ hom]
      exact (mul_le_mul_of_nonneg_left (hγ _) hr.le).trans hηb
    · simp only [hD, if_neg hI]
      exact matrixBound_sub hr.le (hone1 I).1 (hone0 I).1
  have hcD : ∀ I, ‖cf I‖ * D I ≤ ε := fun I => by
    by_cases hI : I ∈ hfin.toFinset
    · simp only [hD, if_pos hI]; exact hδS I hI
    · simp only [hD, if_neg hI]; simpa using hI
  have hdiff := matrixBound_coeffwiseMatrixSum_sub cf (monomialMulMatrix ξ π β1) B hr (monomialMulMatrix ξ π β0) B D (fun I => (hone1 I).1) (fun I => (hone0 I).1)
    hTB hTB hDb hε.le hcD
  have hc0 := matrixConvergesOn_coeffwiseMatrixSum cf (monomialMulMatrix ξ π β0) B hr (fun I => (hone0 I).1) (fun I => (hone0 I).2.1) hTB
  have hc1 := matrixConvergesOn_coeffwiseMatrixSum cf (monomialMulMatrix ξ π β1) B hr (fun I => (hone1 I).1) (fun I => (hone1 I).2.1) hTB
  have hr0 := Rp_matrixOfSum hr cf (monomialMulMatrix ξ π β0) B (fun I => (hone0 I).1) hTB _ (fun I => (hone0 I).2.2) (onS io β0 f)
    (fun k => (coeff_restriction_eq_tsum io β0 f k).1) (fun k => (coeff_restriction_eq_tsum io β0 f k).2)
  have hr1 := Rp_matrixOfSum hr cf (monomialMulMatrix ξ π β1) B (fun I => (hone1 I).1) hTB _ (fun I => (hone1 I).2.2) (onS io β1 f)
    (fun k => (coeff_restriction_eq_tsum io β1 f k).1) (fun k => (coeff_restriction_eq_tsum io β1 f k).2)
  refine ⟨coeffwiseMatrixSum cf (monomialMulMatrix ξ π β0), coeffwiseMatrixSum cf (monomialMulMatrix ξ π β1), fun a b => ⟨hc0 a b, hc1 a b, ?_, ?_⟩,
    fun b => ⟨hr0 b, hr1 b⟩⟩
  · have := hdiff a b
    rwa [Matrix.sub_apply] at this
  · exact constantCoeff_coeffwiseMatrixSum_eq cf (monomialMulMatrix ξ π β1) (monomialMulMatrix ξ π β0) (fun I => monomialMulMatrix_map_constantCoeff_eq β0 β1 I) a b

end
end AbsoluteGrothendieck.W72.Mult
