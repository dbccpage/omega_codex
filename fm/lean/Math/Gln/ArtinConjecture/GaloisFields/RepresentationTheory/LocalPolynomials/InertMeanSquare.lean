import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.InertExpansion
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology Matrix Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_triv7
open ArtinGaloisProofs.MatchedMeanOne ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AW ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf

set_option maxHeartbeats 800000 in
theorem sum_norm_sq_inertExpansion_le (n : ℕ) : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ {sp : Prop} (hsp : ¬ sp), ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic →
    ∀ (μ : Measure (grp n sp)) [IsProbabilityMeasure μ], μ.IsMulLeftInvariant → ∀ (ζ : ℂ) (e : ℕ)
    {ι : Type} (t : Finset ι) (f : ι → grp n sp → ℂ), (∀ i ∈ t, f i ∈ LocPoly n sp ζ e) →
    (∀ i ∈ t, ∀ k ∈ t, ∫ g, f i g * conj (f k g) ∂μ = if i = k then 1 else 0) →
    ∀ (Yb Xb D0 : ℝ), 1 ≤ Yb → 0 ≤ Xb → Xb * Yb ≤ 1 → ∀ y x : Fin n → ℂ,
    (∀ i, ‖y i‖ ≤ Yb) → (∀ i, ‖x i‖ ≤ Xb) → ‖RootFactorSp y x‖ ≤ D0 →
    ∑ i ∈ t, ‖FSp n sp y x (f i)‖ ^ 2 ≤ D0 ^ 2 * K₀ * ((2 * (2 * (2 : ℝ))) ^ 2) ^ e * Yb ^ (2 * e) := by
  obtain ⟨C₀, C₀0, hC₀⟩ := schur_bound n
  obtain ⟨C₁, C₁0, hC₁⟩ := norm_symplecticCharacter_le_two_zpow n
  set Q : ℝ := 2 * (2 * (2 : ℝ)) with hQ
  have hQ1 : 1 ≤ Q := by rw [hQ]; norm_num
  set Kc := Fintype.card ((Fin n ⊕ Fin n) × Fin n) with hKc
  set Ω := (Finset.univ : Finset (Finset ((Fin n ⊕ Fin n) × Fin n))) with hΩ
  set Z : ℝ := C₀ * C₁ * dominantWeightHalfPowSum n * Q ^ Kc with hZ
  have hZ0 : 0 ≤ Z := by have := dominantWeightHalfPowSum_nonneg n; positivity
  refine ⟨(Ω.card : ℝ) ^ 2 * Z ^ 2, by positivity, ?_⟩
  intro sp hsp hSp μ hprob hinv ζ e ι t f hf ho Yb Xb D0 hYb hXb hXY y x hy hx hD
  have hD0 : 0 ≤ D0 := (norm_nonneg _).trans hD
  set N : ℕ := 2 ^ n * n.factorial with hN
  have hNpos : (0 : ℝ) < N := by rw [hN]; exact_mod_cast (by positivity : 0 < 2 ^ n * n.factorial)
  set φ : (Fin n → ℝ) → grp n sp := fun θ => ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.tSp (ep θ))) with hφ
  have hP : ∀ P ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp, ∫ g, P g ∂μ = (N : ℂ)⁻¹ * ∫ θ, P (φ θ) * wSp n θ ∂nu n := by
    intro P hPm
    rw [hSp n sp hsp μ hprob hinv P hPm, torusMean_eq]; rfl
  have hfT : ∀ i ∈ t, f i ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp := fun i hi => mem_tracePolynomials_of_mem_locPoly (hf i hi)
  have hoT : ∀ i ∈ t, ∀ k ∈ t, ∫ θ, f i (φ θ) * conj (f k (φ θ)) * (weylWeightSp n θ : ℂ) ∂nu n =
      if i = k then ((N : ℝ) : ℂ) else 0 := by
    intro i hi k hk
    have hm : (fun g => f i g * conj (f k g)) ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp := Subalgebra.mul_mem _ (hfT i hi) (conj_mem_tracePolynomials (hfT k hk))
    have := hP _ hm
    rw [ho i hi k hk] at this
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
    have e2 : ∫ θ, f i (φ θ) * conj (f k (φ θ)) * (weylWeightSp n θ : ℂ) ∂nu n =
        ∫ θ, (fun g => f i g * conj (f k g)) (φ θ) * wSp n θ ∂nu n := rfl
    rw [e2]
    split_ifs at this ⊢ with hik
    · push_cast; field_simp at this ⊢; linear_combination -this
    · field_simp at this ⊢; linear_combination -this
  have hwt : ∫ θ, weylWeightSp n θ ∂nu n = N := by
    have h1 := hP (fun _ => 1) (Subalgebra.one_mem _)
    have hu : μ.real Set.univ = 1 := by simp [Measure.real, measure_univ]
    simp only [integral_const, hu, one_smul, one_mul] at h1
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
    have e3 : ∫ θ, wSp n θ ∂nu n = N := by field_simp at h1; linear_combination -h1
    have e4 : ∫ θ, wSp n θ ∂nu n = ((∫ θ, weylWeightSp n θ ∂nu n : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]; rfl
    rw [e4] at e3; exact_mod_cast e3
  have hom0 : ∀ θ, 0 ≤ weylWeightSp n θ := fun θ => sq_nonneg _
  have hombd : ∃ M, ∀ θ, ‖(weylWeightSp n θ : ℂ)‖ ≤ M := ⟨_, bd_wSp'⟩
  have hfc : ∀ i, i ∈ t → Continuous fun θ => f i (φ θ) := fun i hi =>
    (continuous_bounded_of_mem_tracePolynomials _ (hfT i hi)).1.comp (continuous_mk_diagonal_symplecticTorus hsp)
  set a : UnitaryLift.Dom n → ℂ := fun μ => SymplecticTransfer.schur μ.1 y with ha
  set H : Finset ((Fin n ⊕ Fin n) × Fin n) → (Fin n → ℝ) → ℂ :=
    fun S θ => ∑ μ ∈ dominantWeightsUpTo n (e + S.card : ℕ), conj (a μ) * conj (mC S θ * UnitaryLift.symplecticCharacter μ.1 (UnitaryLift.symplecticEigenvalues (symplecticTorusUnits θ))) with hH
  set T : Finset ((Fin n ⊕ Fin n) × Fin n) → ι → ℂ :=
    fun S i => ∑ μ ∈ dominantWeightsUpTo n (e + S.card : ℕ), a μ * TorusIntegralSp n sp (f i) S μ with hT
  have hTi : ∀ S i, i ∈ t → T S i = ∫ θ, f i (φ θ) * conj (H S θ) * (weylWeightSp n θ : ℂ) ∂nu n := fun S i hi =>
    sum_torusIntegralSp_eq_integral (f i) (hfT i hi) hsp S _ a
  have hHb : ∀ S θ, ‖H S θ‖ ≤ C₀ * C₁ * dominantWeightHalfPowSum n * Q ^ (e + S.card) * Yb ^ (e + S.card) := by
    intro S θ
    have := norm_sum_schur_spchar_le C₀ C₀0 hC₀ C₁ C₁0 hC₁ Yb hYb y hy S (dominantWeightsUpTo n (e + S.card : ℕ))
      ((e + S.card : ℕ) : ℤ) (fun p hp => mem_dominantWeightsUpTo.1 hp) θ
    refine this.trans (le_of_eq ?_)
    rw [zpow_natCast, hQ, show 2 * (2 * Yb * (2 : ℝ)) = 2 * (2 * (2 : ℝ)) * Yb by ring, mul_pow]; ring
  have hHc : ∀ S, Continuous (H S) := fun S =>
    continuous_finsetSum _ fun μ _ => continuous_const.mul (continuous_conj.comp ((continuous_subsetMonomialSp S).mul (cont_symplecticCharacter_t μ)))
  have hωI : Integrable (weylWeightSp n) (nu n) := by
    have := integrable_nu (fun θ => (weylWeightSp n θ : ℂ)) (continuous_ofReal.comp (continuous_weylWeightSp n)) _ bd_wSp'
    exact this.re.congr (ae_of_all _ fun θ => by simp)
  have hB : ∀ S, ∑ i ∈ t, ‖T S i‖ ^ 2 ≤ N * (N * (C₀ * C₁ * dominantWeightHalfPowSum n * Q ^ (e + S.card) * Yb ^ (e + S.card)) ^ 2) := by
    intro S
    rw [Finset.sum_congr rfl fun i hi => by rw [hTi S i hi]]
    set Hb := C₀ * C₁ * dominantWeightHalfPowSum n * Q ^ (e + S.card) * Yb ^ (e + S.card) with hHbd
    have hb := bessel (weylWeightSp n) (continuous_weylWeightSp n) hom0 hombd (N : ℝ) hNpos t (fun i θ => f i (φ θ))
      (fun i hi => hfc i hi) (fun i hi => by
        obtain ⟨_, C, hC⟩ := continuous_bounded_of_mem_tracePolynomials _ (hfT i hi); exact ⟨C, fun θ => hC _⟩)
      (fun i hi k hk => hoT i hi k hk) (H S) (hHc S) ⟨_, hHb S⟩
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ hNpos.le)
    calc ∫ θ, ‖H S θ‖ ^ 2 * weylWeightSp n θ ∂nu n ≤ ∫ θ, Hb ^ 2 * weylWeightSp n θ ∂nu n := by
          refine integral_mono_of_nonneg (ae_of_all _ fun θ => mul_nonneg (sq_nonneg _) (hom0 θ))
            (hωI.const_mul _) (ae_of_all _ fun θ => ?_)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hHb S θ) 2) (hom0 θ)
      _ = N * Hb ^ 2 := by rw [integral_const_mul, hwt]; ring
  have hsplit : ∀ i ∈ t, FSp n sp y x (f i) =
      ((N : ℕ) : ℂ)⁻¹ * RootFactorSp y x * ∑ S ∈ Ω, cfC x S * T S i := fun i hi =>
    inertExpansion_eq_sum_subsets hsp ζ e (f i) (hf i hi) y x
  rw [Finset.sum_congr rfl fun i hi => by rw [hsplit i hi]]
  have hcs := cs_sum Ω t (fun S => cfC x S) T
  have hfac : ∀ i, ‖((N : ℕ) : ℂ)⁻¹ * RootFactorSp y x * ∑ S ∈ Ω, cfC x S * T S i‖ ^ 2 ≤
      ((N : ℝ)⁻¹ * D0) ^ 2 * ‖∑ S ∈ Ω, cfC x S * T S i‖ ^ 2 := by
    intro i
    rw [norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hD 2)
      (by positivity)) (by positivity)
  have hterm : ∀ S ∈ Ω, ‖cfC x S‖ ^ 2 * ∑ i ∈ t, ‖T S i‖ ^ 2 ≤ N ^ 2 * (Z * Q ^ e * Yb ^ e) ^ 2 := by
    intro S _
    have hc := norm_numeratorCoeffSp_le_pow_card Xb hXb x hx S
    have hso : S.card ≤ Kc := by rw [hKc]; exact Finset.card_le_univ S
    have hXYs : Xb ^ S.card * (Q ^ S.card * Yb ^ S.card) ≤ Q ^ Kc := by
      rw [mul_left_comm, ← mul_pow]
      calc Q ^ S.card * (Xb * Yb) ^ S.card ≤ Q ^ Kc * 1 :=
            mul_le_mul (pow_le_pow_right₀ hQ1 hso) (pow_le_one₀ (mul_nonneg hXb (by linarith)) hXY)
              (by positivity) (by positivity)
        _ = _ := mul_one _
    have hsig := dominantWeightHalfPowSum_nonneg n
    calc ‖cfC x S‖ ^ 2 * ∑ i ∈ t, ‖T S i‖ ^ 2 ≤
          (Xb ^ S.card) ^ 2 * (N * (N * (C₀ * C₁ * dominantWeightHalfPowSum n * Q ^ (e + S.card) * Yb ^ (e + S.card)) ^ 2)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc 2) (hB S) (Finset.sum_nonneg fun _ _ => by positivity)
            (by positivity)
      _ = N ^ 2 * (C₀ * C₁ * dominantWeightHalfPowSum n * Q ^ e * Yb ^ e * (Xb ^ S.card * (Q ^ S.card * Yb ^ S.card))) ^ 2 := by
          rw [pow_add, pow_add]; ring
      _ ≤ N ^ 2 * (C₀ * C₁ * dominantWeightHalfPowSum n * Q ^ e * Yb ^ e * Q ^ Kc) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)
          exact mul_le_mul_of_nonneg_left hXYs (by positivity)
      _ = N ^ 2 * (Z * Q ^ e * Yb ^ e) ^ 2 := by rw [hZ]; ring
  calc ∑ i ∈ t, ‖((N : ℕ) : ℂ)⁻¹ * RootFactorSp y x * ∑ S ∈ Ω, cfC x S * T S i‖ ^ 2
        ≤ ∑ i ∈ t, ((N : ℝ)⁻¹ * D0) ^ 2 * ‖∑ S ∈ Ω, cfC x S * T S i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hfac i
    _ = ((N : ℝ)⁻¹ * D0) ^ 2 * ∑ i ∈ t, ‖∑ S ∈ Ω, cfC x S * T S i‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ((N : ℝ)⁻¹ * D0) ^ 2 * (Ω.card * ∑ S ∈ Ω, ‖cfC x S‖ ^ 2 * ∑ i ∈ t, ‖T S i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ ((N : ℝ)⁻¹ * D0) ^ 2 * (Ω.card * ∑ S ∈ Ω, (N : ℝ) ^ 2 * (Z * Q ^ e * Yb ^ e) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity))
          (by positivity)
    _ = D0 ^ 2 * ((Ω.card : ℝ) ^ 2 * Z ^ 2) * (Q ^ 2) ^ e * Yb ^ (2 * e) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        field_simp
        ring

end ArtinGaloisProofs.a12_l7n_triv7
