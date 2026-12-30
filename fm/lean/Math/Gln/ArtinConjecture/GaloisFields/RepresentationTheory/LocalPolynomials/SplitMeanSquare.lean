import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.LocalPolynomials.SplitCoefficientBound
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology Matrix Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_triv7
open ArtinGaloisProofs.MatchedMeanOne ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AW ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf

set_option maxHeartbeats 800000 in
theorem continuedMeanSU_bd (n : ℕ) : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ {sp : Prop} (hsp : sp), ArtinGalois.BaseChangeLemmaOfInputs.WeylSU →
    ∀ (μ : Measure (grp n sp)) [IsProbabilityMeasure μ], μ.IsMulLeftInvariant → ∀ (ζ : Circle) (e : ℕ)
    {ι : Type} (t : Finset ι) (f : ι → grp n sp → ℂ), (∀ i ∈ t, f i ∈ LocPoly n sp (ζ : ℂ) e) →
    (∀ i ∈ t, ∀ k ∈ t, ∫ g, f i g * conj (f k g) ∂μ = if i = k then 1 else 0) →
    ∀ (Yb Xb D0 : ℝ), 1 ≤ Yb → 0 ≤ Xb → Xb * Yb ≤ 1 → ∀ y0 y1 x0 x1 : Fin n → ℂ,
    (∀ i, ‖y0 i‖ ≤ Yb) → (∀ i, ‖y1 i‖ ≤ Yb) → (∀ i, ‖x0 i‖ ≤ Xb) → (∀ i, ‖x1 i‖ ≤ Xb) →
    ‖RootFactorSU (ζ : ℂ) y0 y1 x0 x1‖ ≤ D0 →
    ∑ i ∈ t, ‖ContinuedMeanSU n sp (ζ : ℂ) y0 y1 x0 x1 (f i)‖ ^ 2 ≤
      D0 ^ 2 * K₀ * ((2 * (2 * (2 : ℝ) ^ (2 * n + 1))) ^ 2) ^ e * Yb ^ (2 * e) := by
  obtain ⟨C₀, C₀0, hC₀⟩ := schur_bound n
  obtain ⟨C₂, C₂0, hC₂⟩ := mix_bd2 n
  set Q : ℝ := 2 * (2 * (2 : ℝ) ^ (2 * n + 1)) with hQ
  have hQ1 : 1 ≤ Q := by
    have : (1 : ℝ) ≤ 2 ^ (2 * n + 1) := one_le_pow₀ (by norm_num)
    rw [hQ]; linarith
  set Kc := Fintype.card (Fin (2 * n + 1) × Fin n) with hKc
  set Ω := (Finset.univ : Finset (Finset (Fin (2 * n + 1) × Fin n))) ×ˢ
    (Finset.univ : Finset (Finset (Fin (2 * n + 1) × Fin n))) with hΩ
  set Z : ℝ := C₀ ^ 2 * C₂ * sig n * Q ^ (2 * Kc) with hZ
  have hZ0 : 0 ≤ Z := by have := sig_nonneg n; positivity
  refine ⟨(Ω.card : ℝ) ^ 2 * Z ^ 2, by positivity, ?_⟩
  intro sp hsp hSU μ hprob hinv ζ e ι t f hf ho Yb Xb D0 hYb hXb hXY y0 y1 x0 x1 hy0 hy1 hx0 hx1 hD
  have hζ : ‖(ζ : ℂ)‖ = 1 := Circle.norm_coe ζ
  have hD0 : 0 ≤ D0 := (norm_nonneg _).trans hD
  set N : ℕ := (2 * n + 1).factorial with hN
  have hNpos : (0 : ℝ) < N := by rw [hN]; exact_mod_cast Nat.factorial_pos _
  set φ : (Fin (2 * n) → ℝ) → grp n sp := fun θ => ArtinGalois.PW.mkG n sp (diagonal (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ))) with hφ
  have hP : ∀ P ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp, ∫ g, P g ∂μ = (N : ℂ)⁻¹ * ∫ θ, P (φ θ) * wSU n θ ∂nu (2 * n) := by
    intro P hPm
    rw [hSU n sp hsp μ hprob hinv P hPm, torusMean_eq]; rfl
  have hfT : ∀ i ∈ t, f i ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp := fun i hi => mem_tracePolynomials_of_mem_locPoly (hf i hi)
  have hoT : ∀ i ∈ t, ∀ k ∈ t, ∫ θ, f i (φ θ) * conj (f k (φ θ)) * (weylWeightSU n θ : ℂ) ∂nu (2 * n) =
      if i = k then ((N : ℝ) : ℂ) else 0 := by
    intro i hi k hk
    have hm : (fun g => f i g * conj (f k g)) ∈ ArtinGalois.BaseChangeLemmaOfInputs.TracePolynomials n sp := Subalgebra.mul_mem _ (hfT i hi) (conj_mem_tracePolynomials (hfT k hk))
    have := hP _ hm
    rw [ho i hi k hk] at this
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
    have e2 : ∫ θ, f i (φ θ) * conj (f k (φ θ)) * (weylWeightSU n θ : ℂ) ∂nu (2 * n) =
        ∫ θ, (fun g => f i g * conj (f k g)) (φ θ) * wSU n θ ∂nu (2 * n) := rfl
    rw [e2]
    split_ifs at this ⊢ with hik
    · push_cast; field_simp at this ⊢; linear_combination -this
    · field_simp at this ⊢; linear_combination -this
  have hwt : ∫ θ, weylWeightSU n θ ∂nu (2 * n) = N := by
    have h1 := hP (fun _ => 1) (Subalgebra.one_mem _)
    have hu : μ.real Set.univ = 1 := by simp [Measure.real, measure_univ]
    simp only [integral_const, hu, one_smul, one_mul] at h1
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
    have e3 : ∫ θ, wSU n θ ∂nu (2 * n) = N := by field_simp at h1; linear_combination -h1
    have e4 : ∫ θ, wSU n θ ∂nu (2 * n) = ((∫ θ, weylWeightSU n θ ∂nu (2 * n) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]; rfl
    rw [e4] at e3; exact_mod_cast e3
  have hom0 : ∀ θ, 0 ≤ weylWeightSU n θ := fun θ => sq_nonneg _
  have hombd : ∃ M, ∀ θ, ‖(weylWeightSU n θ : ℂ)‖ ≤ M := ⟨_, norm_normSq_alternant_snocInvProd_le⟩
  have hfc : ∀ i, i ∈ t → Continuous fun θ => f i (φ θ) := fun i hi =>
    (continuous_bounded_of_mem_tracePolynomials _ (hfT i hi)).1.comp (continuous_mk_diagonal_snocInvProd hsp)
  set a : UnitaryLift.Dom n × UnitaryLift.Dom n → ℂ := fun p =>
    SymplecticTransfer.schur p.1.1 (fun i => (ζ : ℂ) * y0 i) * SymplecticTransfer.schur p.2.1 (fun i => conj (ζ : ℂ) * y1 i) with ha
  set H : (Finset (Fin (2 * n + 1) × Fin n) × Finset (Fin (2 * n + 1) × Fin n)) → (Fin (2 * n) → ℝ) → ℂ :=
    fun o θ => ∑ p ∈ dominantWeightPairsUpTo n (e + o.1.card + o.2.card : ℕ), conj (a p) *
      conj (mS o.1 θ * mS' o.2 θ * SymplecticTransfer.schur (UnitaryLift.mix p.1.1 p.2.1) (ArtinGalois.BaseChangeLemmaOfInputs.snocInvProd (ep θ))) with hH
  set T : (Finset (Fin (2 * n + 1) × Fin n) × Finset (Fin (2 * n + 1) × Fin n)) → ι → ℂ :=
    fun o i => ∑ p ∈ dominantWeightPairsUpTo n (e + o.1.card + o.2.card : ℕ), a p * TorusIntegralSU n sp (f i) o.1 o.2 p with hT
  have hTi : ∀ o i, i ∈ t → T o i = ∫ θ, f i (φ θ) * conj (H o θ) * (weylWeightSU n θ : ℂ) ∂nu (2 * n) := fun o i hi =>
    T_int (f i) (hfT i hi) hsp o.1 o.2 _ a
  have hy0' : ∀ i, ‖(ζ : ℂ) * y0 i‖ ≤ Yb := fun i => by rw [norm_mul, hζ, one_mul]; exact hy0 i
  have hy1' : ∀ i, ‖conj (ζ : ℂ) * y1 i‖ ≤ Yb := fun i => by rw [norm_mul, Complex.norm_conj, hζ, one_mul]; exact hy1 i
  have hHb : ∀ o θ, ‖H o θ‖ ≤ C₀ ^ 2 * C₂ * sig n * Q ^ (e + o.1.card + o.2.card) * Yb ^ (e + o.1.card + o.2.card) := by
    intro o θ
    have := norm_sum_mixedSchur_le C₀ C₀0 hC₀ C₂ C₂0 hC₂ Yb hYb _ _ hy0' hy1' o.1 o.2 (dominantWeightPairsUpTo n (e + o.1.card + o.2.card : ℕ))
      ((e + o.1.card + o.2.card : ℕ) : ℤ) (fun p hp => mem_dominantWeightPairsUpTo.1 hp) θ
    refine this.trans (le_of_eq ?_)
    rw [zpow_natCast, hQ, show 2 * (2 * Yb * (2 : ℝ) ^ (2 * n + 1)) = 2 * (2 * (2 : ℝ) ^ (2 * n + 1)) * Yb by ring,
      mul_pow]; ring
  have hHc : ∀ o, Continuous (H o) := fun o =>
    continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_conj.comp
      (((continuous_subsetMonomialSU o.1).mul (cont_mS' o.2)).mul (cont_schurSU p)))
  have hωI : Integrable (weylWeightSU n) (nu (2 * n)) := by
    have := integrable_nu (fun θ => (weylWeightSU n θ : ℂ)) (continuous_ofReal.comp (continuous_weylWeightSU n)) _ norm_normSq_alternant_snocInvProd_le
    exact this.re.congr (ae_of_all _ fun θ => by simp)
  have hB : ∀ o, ∑ i ∈ t, ‖T o i‖ ^ 2 ≤ N * (N * (C₀ ^ 2 * C₂ * sig n * Q ^ (e + o.1.card + o.2.card) *
      Yb ^ (e + o.1.card + o.2.card)) ^ 2) := by
    intro o
    rw [Finset.sum_congr rfl fun i hi => by rw [hTi o i hi]]
    set Hb := C₀ ^ 2 * C₂ * sig n * Q ^ (e + o.1.card + o.2.card) * Yb ^ (e + o.1.card + o.2.card) with hHbd
    have hb := bessel (weylWeightSU n) (continuous_weylWeightSU n) hom0 hombd (N : ℝ) hNpos t (fun i θ => f i (φ θ))
      (fun i hi => hfc i hi) (fun i hi => by
        obtain ⟨_, C, hC⟩ := continuous_bounded_of_mem_tracePolynomials _ (hfT i hi); exact ⟨C, fun θ => hC _⟩)
      (fun i hi k hk => hoT i hi k hk) (H o) (hHc o) ⟨_, hHb o⟩
    refine hb.trans (mul_le_mul_of_nonneg_left ?_ hNpos.le)
    calc ∫ θ, ‖H o θ‖ ^ 2 * weylWeightSU n θ ∂nu (2 * n) ≤ ∫ θ, Hb ^ 2 * weylWeightSU n θ ∂nu (2 * n) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun θ => mul_nonneg (sq_nonneg _) (hom0 θ))
            (hωI.const_mul _) (ae_of_all _ fun θ => ?_)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hHb o θ) 2) (hom0 θ)
      _ = N * Hb ^ 2 := by rw [integral_const_mul, hwt]; ring
  have hsplit : ∀ i ∈ t, ContinuedMeanSU n sp (ζ : ℂ) y0 y1 x0 x1 (f i) =
      ((N : ℕ) : ℂ)⁻¹ * RootFactorSU (ζ : ℂ) y0 y1 x0 x1 * ∑ o ∈ Ω, numeratorCoeffSU (ζ : ℂ) x0 x1 o.1 o.2 * T o i := fun i hi =>
    continuedMeanSU_split hsp (ζ : ℂ) hζ e (f i) (hf i hi) y0 y1 x0 x1
  rw [Finset.sum_congr rfl fun i hi => by rw [hsplit i hi]]
  have hcs := cs_sum Ω t (fun o => numeratorCoeffSU (ζ : ℂ) x0 x1 o.1 o.2) T
  have hfac : ∀ i, ‖((N : ℕ) : ℂ)⁻¹ * RootFactorSU (ζ : ℂ) y0 y1 x0 x1 * ∑ o ∈ Ω, numeratorCoeffSU (ζ : ℂ) x0 x1 o.1 o.2 * T o i‖ ^ 2 ≤
      ((N : ℝ)⁻¹ * D0) ^ 2 * ‖∑ o ∈ Ω, numeratorCoeffSU (ζ : ℂ) x0 x1 o.1 o.2 * T o i‖ ^ 2 := by
    intro i
    rw [norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hD 2)
      (by positivity)) (by positivity)
  have hterm : ∀ o ∈ Ω, ‖numeratorCoeffSU (ζ : ℂ) x0 x1 o.1 o.2‖ ^ 2 * ∑ i ∈ t, ‖T o i‖ ^ 2 ≤
      N ^ 2 * (Z * Q ^ e * Yb ^ e) ^ 2 := by
    intro o _
    have hc := norm_numeratorCoeffSU_le (ζ : ℂ) hζ Xb hXb x0 x1 hx0 hx1 o.1 o.2
    have hso : o.1.card + o.2.card ≤ 2 * Kc := by
      have a1 := Finset.card_le_univ o.1; have a2 := Finset.card_le_univ o.2; rw [hKc]; omega
    have hXYs : Xb ^ (o.1.card + o.2.card) * (Q ^ (o.1.card + o.2.card) * Yb ^ (o.1.card + o.2.card)) ≤
        Q ^ (2 * Kc) := by
      rw [mul_left_comm, ← mul_pow]
      calc Q ^ (o.1.card + o.2.card) * (Xb * Yb) ^ (o.1.card + o.2.card) ≤ Q ^ (2 * Kc) * 1 :=
            mul_le_mul (pow_le_pow_right₀ hQ1 hso) (pow_le_one₀ (mul_nonneg hXb (by linarith)) hXY)
              (by positivity) (by positivity)
        _ = _ := mul_one _
    have hsig := sig_nonneg n
    calc ‖numeratorCoeffSU (ζ : ℂ) x0 x1 o.1 o.2‖ ^ 2 * ∑ i ∈ t, ‖T o i‖ ^ 2 ≤
          (Xb ^ (o.1.card + o.2.card)) ^ 2 * (N * (N * (C₀ ^ 2 * C₂ * sig n * Q ^ (e + o.1.card + o.2.card) *
            Yb ^ (e + o.1.card + o.2.card)) ^ 2)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc 2) (hB o) (Finset.sum_nonneg fun _ _ => by positivity)
            (by positivity)
      _ = N ^ 2 * (C₀ ^ 2 * C₂ * sig n * Q ^ e * Yb ^ e *
            (Xb ^ (o.1.card + o.2.card) * (Q ^ (o.1.card + o.2.card) * Yb ^ (o.1.card + o.2.card)))) ^ 2 := by
          rw [show e + o.1.card + o.2.card = e + (o.1.card + o.2.card) by ring, pow_add, pow_add]; ring
      _ ≤ N ^ 2 * (C₀ ^ 2 * C₂ * sig n * Q ^ e * Yb ^ e * Q ^ (2 * Kc)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)
          exact mul_le_mul_of_nonneg_left hXYs (by positivity)
      _ = N ^ 2 * (Z * Q ^ e * Yb ^ e) ^ 2 := by rw [hZ]; ring
  calc ∑ i ∈ t, ‖((N : ℕ) : ℂ)⁻¹ * RootFactorSU (ζ : ℂ) y0 y1 x0 x1 * ∑ o ∈ Ω, numeratorCoeffSU (ζ : ℂ) x0 x1 o.1 o.2 * T o i‖ ^ 2
        ≤ ∑ i ∈ t, ((N : ℝ)⁻¹ * D0) ^ 2 * ‖∑ o ∈ Ω, numeratorCoeffSU (ζ : ℂ) x0 x1 o.1 o.2 * T o i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => hfac i
    _ = ((N : ℝ)⁻¹ * D0) ^ 2 * ∑ i ∈ t, ‖∑ o ∈ Ω, numeratorCoeffSU (ζ : ℂ) x0 x1 o.1 o.2 * T o i‖ ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ ((N : ℝ)⁻¹ * D0) ^ 2 * (Ω.card * ∑ o ∈ Ω, ‖numeratorCoeffSU (ζ : ℂ) x0 x1 o.1 o.2‖ ^ 2 * ∑ i ∈ t, ‖T o i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ ((N : ℝ)⁻¹ * D0) ^ 2 * (Ω.card * ∑ o ∈ Ω, (N : ℝ) ^ 2 * (Z * Q ^ e * Yb ^ e) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity))
          (by positivity)
    _ = D0 ^ 2 * ((Ω.card : ℝ) ^ 2 * Z ^ 2) * (Q ^ 2) ^ e * Yb ^ (2 * e) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        field_simp
        ring

end ArtinGaloisProofs.a12_l7n_triv7
