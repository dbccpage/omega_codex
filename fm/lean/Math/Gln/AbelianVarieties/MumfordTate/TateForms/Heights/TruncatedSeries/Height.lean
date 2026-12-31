import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.ValueHomomorphism
import Gln.AbelianVarieties.MumfordTate.TateForms.FormalGeometry.SeriesSummation.Basic
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.HomogenisedBound
open MvPolynomial NumberField Filter
noncomputable section
namespace MumfordTateTateForms.LU.S
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw

theorem slowGrowthTailBound_holds : S.SlowGrowthTailBound := by
  intro p n c _ u hu
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius_lt_one_norm_le hu
  obtain ⟨c', hc'⟩ := exists_poly_mul_geometric_le_inv_pow p c (Fact.out : p.Prime).pos hρ0 hρ1
  refine ⟨c', fun F T M R β hF hT hM => ?_⟩
  classical
  set a : (Fin n →₀ ℕ) → ℂ_[p] := fun γ => ((∏ i, ((γ + β) i).choose (β i) : ℕ) : ℂ_[p]) *
    MvPowerSeries.coeff (γ + β) F * ∏ i, u i ^ γ i with ha
  set G : MvPowerSeries (Fin n) ℂ_[p] := fun γ => ((∏ i, ((γ + β) i).choose (β i) : ℕ) : ℂ_[p]) *
    MvPowerSeries.coeff (γ + β) F with hGd
  have hG : HasPolynomialGrowthCoeff G := by
    refine ⟨((β.degree : ℝ) + 2) ^ c, c, fun γ => ?_⟩
    rw [show MvPowerSeries.coeff γ G = G γ from rfl, hGd, norm_mul]
    have h1 := norm_natCast_padicComplex_le_one₃ (p := p) (∏ i, ((γ + β) i).choose (β i))
    have h2 := hF (γ + β)
    have h3 : ((((γ + β).degree : ℕ) : ℝ) + 2) ^ c ≤ ((β.degree : ℝ) + 2) ^ c * ((γ.degree : ℝ) + 2) ^ c := by
      rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ c
      rw [map_add, Nat.cast_add]
      nlinarith [Nat.cast_nonneg (α := ℝ) γ.degree, Nat.cast_nonneg (α := ℝ) β.degree]
    calc _ ≤ 1 * ((((γ + β).degree : ℕ) : ℝ) + 2) ^ c := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact h3
  have hs : Summable a := HasPolynomialGrowthCoeff.summable hu hG
  set b : (Fin n →₀ ℕ) → ℂ_[p] := fun δ => T.coeff δ * ∏ i, (u i ^ (δ i - β i) * ((δ i).choose (β i) : ℂ_[p])) with hbd
  set g : (Fin n →₀ ℕ) → ℂ_[p] := Set.indicator {γ | M ≤ (γ + β).degree} a with hgd
  have hg : Summable g := hs.indicator _
  have s1 : (aeval (fun i => C (u i) + X i) T : MvPolynomial (Fin n) ℂ_[p]).coeff β = ∑ δ ∈ T.support, b δ := by
    conv_lhs => rw [T.as_sum]
    rw [map_sum, coeff_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [aeval_monomial, algebraMap_eq, coeff_C_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), coeff_prod_C_add_X_pow]
  have s2 : ∑ δ ∈ T.support, b δ = ∑' δ, b δ := by
    refine (tsum_eq_sum fun δ hδ => ?_).symm
    simp only [MvPolynomial.mem_support_iff, not_not] at hδ
    simp only [hbd, hδ, zero_mul]
  have hsupp : Function.support b ⊆ Set.range (· + β) := by
    intro δ hδ
    have hle : β ≤ δ := by
      by_contra h
      rw [Finsupp.le_def] at h
      push_neg at h
      obtain ⟨i, hi⟩ := h
      exact (Function.mem_support.1 hδ) (by
        simp only [hbd]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [Nat.choose_eq_zero_of_lt hi, Nat.cast_zero, mul_zero])))
    exact ⟨δ - β, tsub_add_cancel_of_le hle⟩
  have s3 : ∑' δ, b δ = ∑' γ, b (γ + β) := ((add_left_injective β).tsum_eq hsupp).symm
  have s4 : ∀ γ, b (γ + β) = a γ - g γ := by
    intro γ
    simp only [hbd, ha, hgd, Set.indicator_apply, Set.mem_setOf_eq, hT (γ + β)]
    have e : ∏ i, (u i ^ ((γ + β) i - β i) * (((γ + β) i).choose (β i) : ℂ_[p])) =
        ((∏ i, ((γ + β) i).choose (β i) : ℕ) : ℂ_[p]) * ∏ i, u i ^ γ i := by
      simp only [Finsupp.add_apply, Nat.add_sub_cancel, Finset.prod_mul_distrib, Nat.cast_prod]
      ring
    rw [e]
    split_ifs with h1 h2 h2
    · omega
    · ring
    · ring
    · omega
  have hsum : (aeval (fun i => C (u i) + X i) T : MvPolynomial (Fin n) ℂ_[p]).coeff β = ∑' γ, a γ - ∑' γ, g γ := by
    rw [s1, s2, s3, tsum_congr s4, hs.tsum_sub hg]
  rw [hsum, sub_sub_cancel_left, norm_neg]
  refine ultrametric_norm_tsum_le₂ (by positivity) fun γ => ?_
  by_cases hd : M ≤ (γ + β).degree
  · rw [hgd, Set.indicator_of_mem (show γ ∈ {γ | M ≤ (γ + β).degree} from hd)]
    have hd' : M ≤ γ.degree + β.degree := by rwa [map_add] at hd
    have hm : c' * (R + 1) ≤ γ.degree := by generalize c' * (R + 1) = K at hM ⊢; omega
    have hβ : (β.degree : ℝ) ≤ γ.degree := by
      exact_mod_cast (show β.degree ≤ γ.degree by generalize c' * (R + 1) = K at hM; omega)
    have k1 := norm_natCast_padicComplex_le_one₃ (p := p) (∏ i, ((γ + β) i).choose (β i))
    have k2 := hF (γ + β)
    have k3 := norm_prod_pow_le_pow_degree hρ0 hρ γ
    have k4 := hc' γ.degree R hm
    have k5 : ((((γ + β).degree : ℕ) : ℝ) + 2) ^ c ≤ (2 * (γ.degree : ℝ) + 2) ^ c :=
      pow_le_pow_left₀ (by positivity) (by rw [map_add, Nat.cast_add]; linarith) c
    simp only [ha]
    rw [norm_mul, norm_mul]
    calc _ ≤ (1 * ((((γ + β).degree : ℕ) : ℝ) + 2) ^ c) * ρ ^ γ.degree :=
          mul_le_mul (mul_le_mul k1 k2 (norm_nonneg _) zero_le_one) k3 (norm_nonneg _) (by positivity)
      _ ≤ (2 * (γ.degree : ℝ) + 2) ^ c * ρ ^ γ.degree := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right k5 (pow_nonneg hρ0 _)
      _ ≤ _ := k4
  · rw [hgd, Set.indicator_apply, if_neg (show γ ∉ {γ | M ≤ (γ + β).degree} from hd), norm_zero]
    positivity

theorem truncatedSeriesHeightBound_of_recursion (h : S.TruncatedSeriesRecursion) : S.TruncatedSeriesHeightBound := by
  intro K₀ n g l _ Φ K hfam hle hfin hee p k _ io z v hz hfld hgood hfl
  classical
  have hs : Std Φ K l := ⟨hfam, hle, hfin⟩
  haveI : FiniteDimensional ℚ K := hfin
  haveI : NumberField K := ⟨⟩
  obtain ⟨C₁, hC₁⟩ := exists_norm_coeff_flatSection_series_le_pow hfam io hz hgood v
  obtain ⟨m, CQ, w, hw⟩ := h K₀ n g l Φ K hfam hle hfin hee k
  choose Q hQlow hQ using hw
  have hwK : ∀ i, (w i).1 ⟨z, hz⟩ ∈ K := fun i => apply_mem_of_mem_regular hs hz hfld (w i).2
  let xK : Fin m → K := fun i => ⟨(w i).1 ⟨z, hz⟩, hwK i⟩
  let fK : (Fin (2 * k) → Fin (g + g)) → K := fun t => ⟨fl Φ v t z, hfl t⟩
  have hev : ∀ q : MvPolynomial (Fin m) ℤ, ((aeval w q : RegK Φ K) : BaseFunction Φ) ⟨z, hz⟩ = ((aeval xK q : K) : ℂ) := by
    intro q
    rw [show ((aeval w q : RegK Φ K) : BaseFunction Φ) ⟨z, hz⟩ =
        ((Pi.evalRingHom (fun _ : Φ.T => ℂ) ⟨z, hz⟩).comp (RegK Φ K).subtype) (aeval w q) from rfl,
      ringHom_map_aeval_int₃, show ((aeval xK q : K) : ℂ) = algebraMap K ℂ (aeval xK q) from rfl, ringHom_map_aeval_int₃]
    rfl
  have hcoef : ∀ β s, ((∏ i, (β i).factorial : ℕ) : ℂ) * MvPowerSeries.coeff β (Φ.ser z (fl Φ v s)) =
      ((∑ t, aeval xK (Q β s t) * fK t : K) : ℂ) := by
    intro β s
    have e := hQ β s v ⟨z, hz⟩
    rw [show dy Φ β (fun τ : Φ.T => fl Φ v s τ) ⟨z, hz⟩ = ((∏ i, (β i).factorial : ℕ) : ℂ) *
      MvPowerSeries.coeff β (Φ.ser z (ext Φ fun τ : Φ.T => fl Φ v s τ)) from rfl, ser_res hfam _ hz] at e
    rw [e, IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [IntermediateField.coe_mul, ← hev]
  obtain ⟨y, hy0, hyint⟩ := exists_integral_multiples ℤ ℚ (L := K) (Finset.univ.image xK ∪ Finset.univ.image fK)
  have hX : ∀ i, (y : K) * xK i ∈ integralClosure ℤ K := fun i => by
    rw [mem_integralClosure_iff, ← zsmul_eq_mul]
    exact hyint _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hF : ∀ t, (y : K) * fK t ∈ integralClosure ℤ K := fun t => by
    rw [mem_integralClosure_iff, ← zsmul_eq_mul]
    exact hyint _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
  obtain ⟨H, hH⟩ : ∃ H : ℕ, ∀ σ : K →+* ℂ, ‖σ (y : K)‖ ≤ 2 ^ H ∧ (∀ i, ‖σ ((y : K) * xK i)‖ ≤ 2 ^ H) ∧
      ∀ t, ‖σ ((y : K) * fK t)‖ ≤ 2 ^ H := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun σ : K →+* ℂ => ‖σ (y : K)‖ + ∑ i, ‖σ ((y : K) * xK i)‖ +
      ∑ t, ‖σ ((y : K) * fK t)‖).bddAbove
    obtain ⟨H, hH⟩ := pow_unbounded_of_one_lt B (one_lt_two : (1 : ℝ) < 2)
    refine ⟨H, fun σ => ?_⟩
    have hb : ‖σ (y : K)‖ + ∑ i, ‖σ ((y : K) * xK i)‖ + ∑ t, ‖σ ((y : K) * fK t)‖ ≤ B := hB ⟨σ, rfl⟩
    have n0 := norm_nonneg (σ (y : K))
    have n1 : 0 ≤ ∑ i, ‖σ ((y : K) * xK i)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have n2 : 0 ≤ ∑ t, ‖σ ((y : K) * fK t)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine ⟨by linarith, fun i => ?_, fun t => ?_⟩
    · have := Finset.single_le_sum (f := fun i => ‖σ ((y : K) * xK i)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      linarith
    · have := Finset.single_le_sum (f := fun t => ‖σ ((y : K) * fK t)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ t)
      linarith
  set T₀ := Fintype.card (Fin (2 * k) → Fin (g + g)) with hT₀
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 2 * n + T₀ + CQ * m + CQ + H * CQ + H + 2 * C₁ + 1 := ⟨_, rfl⟩
  have hC2 : 2 * C₁ ≤ C := by rw [hC]; exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ 1)
  have hC1 : 1 ≤ C := by rw [hC]; exact Nat.le_add_left 1 _
  refine ⟨C, fun s β => ?_, fun M => ?_⟩
  · have h0 : (0 : ℝ) ≤ β.degree := Nat.cast_nonneg _
    exact (hC₁ s β).trans (pow_le_pow_right₀ (by linarith) (by omega))
  set L₂ := Nat.log 2 (M + 2) with hL₂
  have hL1 : 1 ≤ L₂ := Nat.le_log_of_pow_le one_lt_two (by omega)
  set P := (M + 1) * L₂ with hP
  have hPM : M + 1 ≤ P := by rw [hP]; simpa using Nat.mul_le_mul_left (M + 1) hL1
  have hP1 : 1 ≤ P := by omega
  have hM2 : M + 2 < 2 ^ (L₂ + 1) := Nat.lt_pow_succ_log_self one_lt_two (M + 2)
  set E := CQ * (M + 1) * L₂ with hE
  have hEP : E = CQ * P := by rw [hE, hP]; ring
  have hBd : C * (M + 1) * L₂ = C * P := by rw [hP]; ring
  let S : Finset (Fin n →₀ ℕ) := ((Fintype.piFinset fun _ : Fin n => Finset.range M).image
    Finsupp.equivFunOnFinite.symm).filter (fun β => β.degree < M)
  have hS : ∀ β, β ∈ S ↔ β.degree < M := by
    intro β
    simp only [S, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨⟨β, fun i => lt_of_le_of_lt (Finsupp.le_degree i β) h, Finsupp.equivFunOnFinite_symm_coe β⟩, h⟩
  let c : (Fin (2 * k) → Fin (g + g)) → (Fin n →₀ ℕ) → K := fun s β =>
    ((∏ i, (β i).factorial : ℕ) : K)⁻¹ * ∑ t, aeval xK (Q β s t) * fK t
  have hc : ∀ s β, ((c s β : K) : ℂ) = MvPowerSeries.coeff β (Φ.ser z (fl Φ v s)) := by
    intro s β
    have hne : ((∏ i, (β i).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _)
    have hnat : (((∏ i, (β i).factorial : ℕ) : K) : ℂ) = ((∏ i, (β i).factorial : ℕ) : ℂ) :=
      map_natCast (algebraMap K ℂ) _
    simp only [c]
    rw [IntermediateField.coe_mul, IntermediateField.coe_inv, hnat, ← hcoef β s, inv_mul_cancel_left₀ hne]
  let T : (Fin (2 * k) → Fin (g + g)) → MvPolynomial (Fin n) K := fun s => ∑ β ∈ S, monomial β (c s β)
  have hT : ∀ s β, (T s).coeff β = if β.degree < M then c s β else 0 := by
    intro s β
    simp only [T, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    exact if_congr (hS β) rfl rfl
  have hdvd : ∀ β : Fin n →₀ ℕ, β.degree < M → (∏ i, (β i).factorial) ∣ M.factorial ^ n := by
    intro β hb
    have e : M.factorial ^ n = ∏ _i : Fin n, M.factorial := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [e]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ =>
      Nat.factorial_dvd_factorial ((Finsupp.le_degree i β).trans hb.le)
  have hlow : ∀ β s t, β.degree < M → (Q β s t).totalDegree ≤ E ∧ ∀ μ, |(Q β s t).coeff μ| ≤ 2 ^ E := by
    intro β s t hb
    have hle : CQ * (β.degree + 1) * Nat.log 2 (β.degree + 2) ≤ E :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.log_mono_right (by omega))
    obtain ⟨h1, h2⟩ := hQlow β s t
    exact ⟨h1.trans hle, fun μ => (h2 μ).trans (pow_le_pow_right₀ (by norm_num) hle)⟩
  have hfac : ((M.factorial ^ n : ℕ) : ℝ) ≤ 2 ^ ((L₂ + 1) * M * n) := by
    have e1 : M.factorial ≤ 2 ^ ((L₂ + 1) * M) :=
      (Nat.factorial_le_pow M).trans ((Nat.pow_le_pow_left (show M ≤ 2 ^ (L₂ + 1) by omega) M).trans
        (le_of_eq (by rw [← pow_mul])))
    have e2 : M.factorial ^ n ≤ 2 ^ ((L₂ + 1) * M * n) :=
      (Nat.pow_le_pow_left e1 n).trans (le_of_eq (by rw [← pow_mul]))
    exact_mod_cast e2
  set N : K := ((M.factorial ^ n : ℕ) : K) * (y : K) ^ (E + 1) with hN
  have hNi : N ∈ integralClosure ℤ K :=
    mul_mem (natCast_mem _ _) (pow_mem (intCast_mem _ _) _)
  have hN0 : N ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 (pow_ne_zero _ (Nat.factorial_ne_zero _)))
    (pow_ne_zero _ (Int.cast_ne_zero.2 hy0))

  have hML : M ≤ L₂ * M := by simpa using Nat.mul_le_mul_right M hL1
  have hLM : (L₂ + 1) * M ≤ 2 * P := by rw [hP]; linarith only [hML, Nat.zero_le L₂]
  have a1 : (L₂ + 1) * M * n ≤ 2 * n * P := by linarith only [Nat.mul_le_mul_right n hLM]
  have a2 : T₀ ≤ T₀ * P := by simpa using Nat.mul_le_mul_left T₀ hP1
  have a3 : H ≤ H * P := by simpa using Nat.mul_le_mul_left H hP1
  have hCP : P ≤ C * P := by simpa using Nat.mul_le_mul_right P hC1
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  refine ⟨T, fun s β => ?_, ⟨N, hNi⟩, ?_, ?_, fun s => ⟨?_, fun β => ⟨?_, ?_⟩⟩⟩
  · rw [hT]
    split_ifs with hb
    · exact hc s β
    · simp
  · intro h0
    exact hN0 (by simpa using congrArg (fun u : 𝓞 K => (u : K)) h0)
  · intro σ
    change ‖σ N‖ ≤ _
    rw [hN, map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
    calc _ ≤ (2 : ℝ) ^ ((L₂ + 1) * M * n) * ((2 : ℝ) ^ H) ^ (E + 1) :=
          mul_le_mul hfac (pow_le_pow_left₀ (norm_nonneg _) (hH σ).1 _) (by positivity) (by positivity)
      _ = 2 ^ ((L₂ + 1) * M * n + H * (E + 1)) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := pow_le_pow_right₀ one_le_two (by
          rw [hBd, hEP, hC]
          linarith only [a1, a3, Nat.zero_le (T₀ * P), Nat.zero_le (CQ * m * P), Nat.zero_le (CQ * P),
            Nat.zero_le (C₁ * P), Nat.zero_le P])
  · unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun μ hμ => ?_
    have hμ' : μ.degree < M := by
      by_contra hb
      exact (MvPolynomial.mem_support_iff.1 hμ) (by rw [hT, if_neg hb])
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finsupp.degree_eq_sum]
    calc μ.degree ≤ M := hμ'.le
      _ ≤ C * (M + 1) * L₂ := by rw [hBd]; exact le_trans (by omega) hCP
  · rw [RingHom.comp_apply, hT]
    split_ifs with hb
    · rw [show algebraMap K ℂ (c s β) = ((c s β : K) : ℂ) from rfl, hc]
      have hb2 : β.degree + 2 ≤ 2 ^ (2 * L₂) := by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show L₂ + 1 ≤ 2 * L₂ by omega)
        omega
      have hbase : (β.degree : ℝ) + 2 ≤ (2 : ℝ) ^ (2 * L₂) := by exact_mod_cast hb2
      calc _ ≤ ((β.degree : ℝ) + 2) ^ C₁ := hC₁ s β
        _ ≤ ((2 : ℝ) ^ (2 * L₂)) ^ C₁ := pow_le_pow_left₀ (by positivity) hbase C₁
        _ = (2 : ℝ) ^ (2 * L₂ * C₁) := (pow_mul _ _ _).symm
        _ ≤ (p : ℝ) ^ (2 * L₂ * C₁) := pow_le_pow_left₀ (by norm_num) hp2 _
        _ ≤ (p : ℝ) ^ (C * L₂) := pow_le_pow_right₀ (by linarith)
            (by rw [show 2 * L₂ * C₁ = (2 * C₁) * L₂ by ring]; exact Nat.mul_le_mul_right _ hC2)
    · simp only [map_zero, norm_zero]; positivity
  · by_cases hb : β.degree < M
    · let Z : (Fin (2 * k) → Fin (g + g)) → K := fun t => ∑ μ ∈ (Q β s t).support,
        ((Q β s t).coeff μ : K) * (y : K) ^ (E - μ.degree) * ∏ i, ((y : K) * xK i) ^ μ i
      have hZ : ∀ t, Z t = (y : K) ^ E * aeval xK (Q β s t) := fun t =>
        homogenised_sum_eq_pow_mul_aeval _ E (hlow β s t hb).1 (y : K) xK
      have hZi : ∀ t, Z t ∈ integralClosure ℤ K := fun t => sum_mem fun μ _ =>
        mul_mem (mul_mem (intCast_mem _ _) (pow_mem (intCast_mem _ _) _)) (prod_mem fun i _ => pow_mem (hX i) _)
      let q : ℕ := M.factorial ^ n / ∏ i, (β i).factorial
      let Y : K := (q : K) * ∑ t, Z t * ((y : K) * fK t)
      have hYi : Y ∈ integralClosure ℤ K := mul_mem (natCast_mem _ _) (sum_mem fun t _ => mul_mem (hZi t) (hF t))
      refine ⟨⟨Y, hYi⟩, fun σ => ?_, ?_⟩
      · change ‖σ Y‖ ≤ _
        have hz : ∀ t, ‖σ (Z t)‖ ≤ (((E + 1) ^ m : ℕ) : ℝ) * ((2 : ℝ) ^ E * 2 ^ (H * E)) := fun t =>
          norm_embedding_homogenised_sum_le σ (Q β s t) E E H (hlow β s t hb).1 (hlow β s t hb).2 (y : K) (fun i => (y : K) * xK i)
            (hH σ).1 (hH σ).2.1
        have hq : (q : ℝ) ≤ ((M.factorial ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.div_le_self _ _
        have e0 : ‖σ Y‖ ≤ (q : ℝ) * ∑ t, ‖σ (Z t)‖ * ‖σ ((y : K) * fK t)‖ := by
          rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, map_sum]
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_))
            (Nat.cast_nonneg _)
          rw [map_mul, norm_mul]
        have e1 : ∑ t, ‖σ (Z t)‖ * ‖σ ((y : K) * fK t)‖ ≤
            (T₀ : ℝ) * ((((E + 1) ^ m : ℕ) : ℝ) * ((2 : ℝ) ^ E * 2 ^ (H * E)) * 2 ^ H) := by
          calc _ ≤ ∑ _t : (Fin (2 * k) → Fin (g + g)), (((E + 1) ^ m : ℕ) : ℝ) * ((2 : ℝ) ^ E * 2 ^ (H * E)) * 2 ^ H :=
                Finset.sum_le_sum fun t _ => mul_le_mul (hz t) ((hH σ).2.2 t) (norm_nonneg _) (by positivity)
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hT2 : (T₀ : ℝ) ≤ 2 ^ T₀ := by exact_mod_cast T₀.lt_two_pow_self.le
        have hE2 : (((E + 1) ^ m : ℕ) : ℝ) ≤ 2 ^ (E * m) := by
          have : (E + 1) ^ m ≤ 2 ^ (E * m) :=
            (Nat.pow_le_pow_left E.lt_two_pow_self m).trans (le_of_eq (by rw [← pow_mul]))
          exact_mod_cast this
        calc ‖σ Y‖ ≤ (q : ℝ) * ((T₀ : ℝ) * ((((E + 1) ^ m : ℕ) : ℝ) * ((2 : ℝ) ^ E * 2 ^ (H * E)) * 2 ^ H)) :=
              e0.trans (mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg _))
          _ ≤ (2 : ℝ) ^ ((L₂ + 1) * M * n) * ((2 : ℝ) ^ T₀ * ((2 : ℝ) ^ (E * m) * ((2 : ℝ) ^ E * 2 ^ (H * E)) * 2 ^ H)) := by
              refine mul_le_mul (hq.trans hfac) (mul_le_mul hT2 ?_ (by positivity) (by positivity))
                (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE2 (by positivity)) (by positivity)
          _ = (2 : ℝ) ^ ((L₂ + 1) * M * n + (T₀ + (E * m + (E + H * E) + H))) := by ring
          _ ≤ _ := pow_le_pow_right₀ one_le_two (by
              rw [hBd, hEP, hC]
              linarith only [a1, a2, a3, Nat.zero_le (C₁ * P), Nat.zero_le P])
      · change Y = N * (T s).coeff β
        have hne' : ((∏ i, (β i).factorial : ℕ) : K) ≠ 0 :=
          Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _)
        rw [hT, if_pos hb]
        simp only [Y, c, q, hN, hZ]
        rw [Nat.cast_div (hdvd β hb) hne', Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [div_eq_mul_inv, pow_succ]
        ring
    · refine ⟨0, fun σ => ?_, ?_⟩
      · simp
      · rw [hT, if_neg hb]
        simp

end MumfordTateTateForms.LU.S
