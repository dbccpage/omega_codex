import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LogSubstitutionSurjectivity.RestrictedSeries

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Surj

open MvPowerSeries Filter Topology AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem scaledMonomialSubstSum_add {a : MvPowerSeries (Fin 1) K} (ha0 : constantCoeff a = 0) (π : K) (q : ℕ)
    (f g : Fin q → MvPowerSeries (Fin 1) K) :
    scaledMonomialSubstSum a π q (f + g) = scaledMonomialSubstSum a π q f + scaledMonomialSubstSum a π q g := by
  unfold scaledMonomialSubstSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, subst_add (hasSubst_fin_one_of_constantCoeff_zero ha0), mul_add]

theorem scaledMonomialSubstSum_zero {a : MvPowerSeries (Fin 1) K} (ha0 : constantCoeff a = 0) (π : K) (q : ℕ) :
    scaledMonomialSubstSum a π q 0 = 0 := by
  have h : (0 : Fin q → MvPowerSeries (Fin 1) K) = 0 - 0 := (sub_zero _).symm
  rw [h, scaledMonomialSubstSum_sub ha0, sub_self]

def successiveApproximation {q : ℕ} (Φ : (Fin q → MvPowerSeries (Fin 1) K) → MvPowerSeries (Fin 1) K)
    (Ψ : MvPowerSeries (Fin 1) K → Fin q → MvPowerSeries (Fin 1) K)
    (g : MvPowerSeries (Fin 1) K) : ℕ → Fin q → MvPowerSeries (Fin 1) K
  | 0 => 0
  | k + 1 => successiveApproximation Φ Ψ g k + Ψ (g - Φ (successiveApproximation Φ Ψ g k))

theorem successiveApproximation_zero {q : ℕ} (Φ : (Fin q → MvPowerSeries (Fin 1) K) → MvPowerSeries (Fin 1) K)
    (Ψ : MvPowerSeries (Fin 1) K → Fin q → MvPowerSeries (Fin 1) K)
    (g : MvPowerSeries (Fin 1) K) : successiveApproximation Φ Ψ g 0 = 0 := rfl

theorem successiveApproximation_succ {q : ℕ} (Φ : (Fin q → MvPowerSeries (Fin 1) K) → MvPowerSeries (Fin 1) K)
    (Ψ : MvPowerSeries (Fin 1) K → Fin q → MvPowerSeries (Fin 1) K)
    (g : MvPowerSeries (Fin 1) K) (k : ℕ) :
    successiveApproximation Φ Ψ g (k + 1) = successiveApproximation Φ Ψ g k + Ψ (g - Φ (successiveApproximation Φ Ψ g k)) := rfl

theorem scaledLog_substSum_surjective [CompleteSpace K] {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) (n : ℕ) {π : K} (hπ : ‖π‖ = levelRadius p n)
    {g : MvPowerSeries (Fin 1) K} (hg : g ∈ tateAlgebraEqualRadius K 1 (levelRadius p n)) :
    ∃ f : Fin (p ^ (n + 1)) → MvPowerSeries (Fin 1) K, (∀ i, f i ∈ tateAlgebraEqualRadius K 1 1) ∧
      scaledMonomialSubstSum (scaledLogSeries K p n) π (p ^ (n + 1)) f = g ∧
      (⨆ i, polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (f i)) =
        polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) g := by
  classical
  have hq1 : 1 ≤ p ^ (n + 1) := Nat.one_le_pow _ _ hp.pos
  have hr0 : 0 < levelRadius p n := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hth := contractionBound_lt_one hp
  have hth0 := contractionBound_nonneg p
  set c : K := (-1 : K) ^ (p ^ (n + 1) + 1) * (p : K) ^ n / ((p ^ (n + 1) : ℕ) : K) with hcdef
  have hc : ‖c‖ * levelRadius p n ^ (p ^ (n + 1)) = 1 := by
    rw [hcdef, mul_div_assoc, norm_neg_one_pow_mul]; exact scaledLogSeries_norm_q hp hpK n
  have hc0 : c ≠ 0 := by
    intro h; rw [h, norm_zero, zero_mul] at hc; exact zero_ne_one hc
  have hπ0 : π ≠ 0 := by
    intro h; rw [h, norm_zero] at hπ; exact hr0.ne hπ
  have hlead := scaledLogLeadingTerm_eq (K := K) p n
  rw [← hcdef] at hlead
  have hsiT := scaledLogSeries_tate (K := K) hp hpK n
  have hsi0 := scaledLogSeries_const (K := K) p n
  have hsi1 := scaledLogSeries_gauss_le_one (K := K) hp hp3 hpK n
  have hPterm : ∀ (f : Fin (p ^ (n + 1)) → MvPowerSeries (Fin 1) K) (M : ℝ), 0 ≤ M →
      (∀ i d, ‖coeff d (f i)‖ ≤ M) → ∀ m : ℕ,
      ‖coeff (Finsupp.single (0 : Fin 1) m) (scaledMonomialSubstSum (scaledLogSeries K p n) π (p ^ (n + 1)) f)‖ *
        levelRadius p n ^ m ≤ M := by
    intro f M hM hf m
    rw [scaledMonomialSubstSum_eq]
    exact scaledMonomialSum_term hr0 hπ _ _ hM
      (fun i m => norm_coeff_subst_mul_pow_le₂ hr0.le hsiT hsi0 hsi1 (f i) hM (hf i) m) m
  have hNorm_shift_J_mul_le : ∀ (f : Fin (p ^ (n + 1)) → MvPowerSeries (Fin 1) K) (M : ℝ), 0 ≤ M →
      (∀ i d, ‖coeff d (f i)‖ ≤ M) → ∀ m : ℕ,
      ‖coeff (Finsupp.single (0 : Fin 1) m) (scaledMonomialSubstSum (scaledLogSeries K p n) π (p ^ (n + 1)) f -
        scaledMonomialSubstSum (scaledLogLeadingTerm K p n) π (p ^ (n + 1)) f)‖ * levelRadius p n ^ m ≤ M * contractionBound p := by
    intro f M hM hf m
    have hE : scaledMonomialSubstSum (scaledLogSeries K p n) π (p ^ (n + 1)) f -
        scaledMonomialSubstSum (scaledLogLeadingTerm K p n) π (p ^ (n + 1)) f =
        scaledMonomialSum π (p ^ (n + 1)) (fun i => subst (fun _ : Fin 1 => scaledLogSeries K p n) (f i) -
          subst (fun _ : Fin 1 => scaledLogLeadingTerm K p n) (f i)) := by
      rw [scaledMonomialSubstSum_eq, scaledMonomialSubstSum_eq]
      unfold scaledMonomialSum
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hE]
    apply scaledMonomialSum_term hr0 hπ _ _ (mul_nonneg hM hth0)
    intro i m
    have h1 := subst_sub_term hr0.le hsiT (scaledLogLeadingTerm_tate p n _) hsi0 (scaledLogLeadingTerm_const hp n)
      hsi1 (gauss_lead hp hpK n).le (f i) hM (hf i) (Finsupp.single 0 m)
    rw [Finsupp.single_eq_same] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (gauss_err hp hp3 hpK n) hM)
  set B := polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) g with hBdef
  have hB0 : 0 ≤ B := oneVarGaussNorm_nonneg g
  have hgB : ∀ m : ℕ, ‖coeff (Finsupp.single (0 : Fin 1) m) g‖ * levelRadius p n ^ m ≤ B := by
    intro m
    have := norm_coeff_mul_pow_le_oneVarGaussNorm hg (Finsupp.single 0 m)
    rwa [Finsupp.single_eq_same] at this
  set Φ : (Fin (p ^ (n + 1)) → MvPowerSeries (Fin 1) K) → MvPowerSeries (Fin 1) K :=
    fun f => scaledMonomialSubstSum (scaledLogSeries K p n) π (p ^ (n + 1)) f with hΦ
  set Ψ : MvPowerSeries (Fin 1) K → Fin (p ^ (n + 1)) → MvPowerSeries (Fin 1) K :=
    residueClassReindex π c (p ^ (n + 1)) with hΨ
  set F := successiveApproximation Φ Ψ g with hF
  have hinv : ∀ k, (∀ i, F k i ∈ tateAlgebraEqualRadius K 1 1) ∧
      ∀ m : ℕ, ‖coeff (Finsupp.single (0 : Fin 1) m) (g - Φ (F k))‖ * levelRadius p n ^ m ≤
        B * contractionBound p ^ k := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun i => ?_, fun m => ?_⟩
      · rw [hF, successiveApproximation_zero]; exact Subring.zero_mem _
      · rw [hF, successiveApproximation_zero, hΦ]
        simp only
        rw [scaledMonomialSubstSum_zero hsi0, sub_zero, pow_zero, mul_one]
        exact hgB m
    | succ k ih =>
      have heT : g - Φ (F k) ∈ tateAlgebraEqualRadius K 1 (levelRadius p n) :=
        sub_mem hg (scaledMonomialSubstSum_mem_tateAlgebraEqualRadius hr0.le hsiT hsi0 hsi1 π _ ih.1)
      have hdB : ∀ i d, ‖coeff d (Ψ (g - Φ (F k)) i)‖ ≤ B * contractionBound p ^ k := by
        intro i d
        obtain ⟨j, rfl⟩ : ∃ j, d = Finsupp.single 0 j := ⟨d 0, finsupp_fin_one_eq_single₅ d⟩
        rw [hΨ, residueClassReindex_norm hπ hc]
        exact ih.2 _
      refine ⟨fun i => ?_, fun m => ?_⟩
      · rw [hF, successiveApproximation_succ]
        exact Subring.add_mem _ (ih.1 i) (residueClassReindex_tate hq1 hπ hc heT i)
      · have hE : g - Φ (F (k + 1)) = -(scaledMonomialSubstSum (scaledLogSeries K p n) π (p ^ (n + 1))
            (Ψ (g - Φ (F k))) - scaledMonomialSubstSum (scaledLogLeadingTerm K p n) π (p ^ (n + 1)) (Ψ (g - Φ (F k)))) := by
          have h0 : scaledMonomialSubstSum (scaledLogLeadingTerm K p n) π (p ^ (n + 1)) (Ψ (g - Φ (F k))) = g - Φ (F k) := by
            rw [hlead, hΨ]; exact ph0_inv hq1 hπ0 hc0 _
          rw [h0, hF, successiveApproximation_succ, ← hF, hΦ]
          simp only
          rw [scaledMonomialSubstSum_add hsi0]
          ring
        rw [hE, map_neg, norm_neg]
        have hpow : B * contractionBound p ^ (k + 1) = B * contractionBound p ^ k * contractionBound p := by ring
        rw [hpow]
        exact hNorm_shift_J_mul_le _ _ (mul_nonneg hB0 (pow_nonneg hth0 k)) hdB m
  have hstep : ∀ k i t, ‖coeff t (F (k + 1) i) - coeff t (F k i)‖ ≤ B * contractionBound p ^ k := by
    intro k i t
    obtain ⟨j, rfl⟩ : ∃ j, t = Finsupp.single 0 j := ⟨t 0, finsupp_fin_one_eq_single₅ t⟩
    have h1 : coeff (Finsupp.single (0 : Fin 1) j) (F (k + 1) i) -
        coeff (Finsupp.single (0 : Fin 1) j) (F k i) =
        coeff (Finsupp.single (0 : Fin 1) j) (Ψ (g - Φ (F k)) i) := by
      rw [hF, successiveApproximation_succ, Pi.add_apply, map_add]; ring
    rw [h1, hΨ, residueClassReindex_norm hπ hc]
    exact (hinv k).2 _
  have hu : ∀ i t k, dist (coeff t (F k i)) (coeff t (F (k + 1) i)) ≤ B * contractionBound p ^ k := by
    intro i t k
    rw [dist_comm, dist_eq_norm]
    exact hstep k i t
  have hcs : ∀ i t, CauchySeq fun k => coeff t (F k i) :=
    fun i t => cauchySeq_of_le_geometric (contractionBound p) B hth (hu i t)
  choose L hL using fun i t => cauchySeq_tendsto_of_complete (hcs i t)
  set f : Fin (p ^ (n + 1)) → MvPowerSeries (Fin 1) K := fun i => L i with hfdef
  set C := B / (1 - contractionBound p) with hCdef
  have hC0 : 0 ≤ C := div_nonneg hB0 (by linarith)
  have hdist : ∀ k i t, ‖coeff t (f i - F k i)‖ ≤ C * contractionBound p ^ k := by
    intro k i t
    have h := dist_le_of_le_geometric_of_tendsto (contractionBound p) B hth (hu i t) (hL i t) k
    rw [dist_comm, dist_eq_norm] at h
    rw [map_sub]
    calc _ ≤ B * contractionBound p ^ k / (1 - contractionBound p) := h
      _ = C * contractionBound p ^ k := by rw [hCdef]; ring
  have hfT : ∀ i, f i ∈ tateAlgebraEqualRadius K 1 1 := by
    intro i
    apply tate_of_approx zero_le_one
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (C + 1) by positivity) hth
    refine ⟨F k i, (hinv k).1 i, fun m => ?_⟩
    rw [one_pow, mul_one]
    rw [lt_div_iff₀ (by positivity)] at hk
    have h1 := hdist k i (Finsupp.single 0 m)
    have h2 : 0 ≤ contractionBound p ^ k := pow_nonneg hth0 k
    nlinarith
  have hsol : Φ f = g := by
    refine MvPowerSeries.ext fun t => ?_
    obtain ⟨m, rfl⟩ : ∃ m, t = Finsupp.single 0 m := ⟨t 0, finsupp_fin_one_eq_single₅ t⟩
    have hbound : ∀ k, ‖coeff (Finsupp.single (0 : Fin 1) m) (g - Φ f)‖ * levelRadius p n ^ m ≤
        (B + C) * contractionBound p ^ k := by
      intro k
      have hE : g - Φ f = (g - Φ (F k)) - Φ (f - F k) := by
        rw [hΦ]; simp only; rw [scaledMonomialSubstSum_sub hsi0]; ring
      rw [hE, map_sub]
      have h1 := (hinv k).2 m
      have h2 := hPterm (f - F k) (C * contractionBound p ^ k) (mul_nonneg hC0 (pow_nonneg hth0 k))
        (fun i d => hdist k i d) m
      have h3 := IsUltrametricDist.norm_add_le_max
        (coeff (Finsupp.single (0 : Fin 1) m) (g - Φ (F k)))
        (-coeff (Finsupp.single (0 : Fin 1) m) (Φ (f - F k)))
      rw [← sub_eq_add_neg, norm_neg] at h3
      have hrm : 0 ≤ levelRadius p n ^ m := pow_nonneg hr0.le m
      have h4 := mul_le_mul_of_nonneg_right h3 hrm
      rw [max_mul_of_nonneg _ _ hrm] at h4
      have h5 : 0 ≤ contractionBound p ^ k := pow_nonneg hth0 k
      refine h4.trans (max_le ?_ ?_)
      · nlinarith
      · exact h2.trans (by nlinarith)
    have hlim : Tendsto (fun k : ℕ => (B + C) * contractionBound p ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hth0 hth).const_mul (B + C)
    have hle := ge_of_tendsto' hlim hbound
    have hrm : 0 < levelRadius p n ^ m := pow_pos hr0 m
    have hz : ‖coeff (Finsupp.single (0 : Fin 1) m) (g - Φ f)‖ = 0 := by
      have := mul_nonneg (norm_nonneg (coeff (Finsupp.single (0 : Fin 1) m) (g - Φ f))) hrm.le
      have h0 : ‖coeff (Finsupp.single (0 : Fin 1) m) (g - Φ f)‖ * levelRadius p n ^ m = 0 :=
        le_antisymm hle this
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · exact absurd h hrm.ne'
    rw [norm_eq_zero, map_sub, sub_eq_zero] at hz
    exact hz.symm
  refine ⟨f, hfT, hsol, ?_⟩
  have hiso := gaussNorm_scaledLog_substSum_eq_iSup hp hp3 hpK n hπ f hfT
  rw [show scaledMonomialSubstSum (scaledLogSeries K p n) π (p ^ (n + 1)) f = g from hsol] at hiso
  exact hiso.symm

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Surj
