import Gln.ArtinConjecture.GaloisFields.LFunctions.Matchings.ErrorBound
set_option autoImplicit false
open MeasureTheory Complex
open scoped Classical
noncomputable section
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGaloisProofs.KeptTermsContourShift

theorem ArtinGalois.ContourShiftClaims.kComb_holds : ArtinGalois.ContourShiftClaims.LineShiftStepIteration := by
  intro hStep hCont hT hRR hCE B c W hAx m
  obtain ⟨Kc, hKc⟩ := hAx.a4.count
  obtain ⟨K₁, T₁, hK₁, hst⟩ := hStep hCont B c W hAx hT hRR hCE (m + ⌈c.C₁ * c.C * c.R⌉₊)
  refine ⟨((c.R : ℝ) + 1) * ((c.R : ℝ) + 2) ^ c.R * (1 + |Kc|) ^ c.R * K₁, T₁, by positivity, fun i hTi => ?_⟩
  intro M hCh Φ b hPerm hbd hdiff
  have hst' := hst i hTi M hCh Φ b ⟨hPerm, hbd, hdiff⟩
  have hT2 : 2 ≤ W.T i := hAx.T1 i
  have hH : 1 ≤ W.H c i := Real.one_le_rpow (by linarith) (by linarith [hAx.A1.2.1])
  obtain ⟨hfinP, hcardP⟩ := hKc (W.H c i) hH
  have hb0 : 0 ≤ b := le_trans (norm_nonneg _) (hbd [] (by simp [Strip]) (by simp [rkL]))
  have hX0 : 0 ≤ W.X i := by unfold TowerWithFamilies.X; positivity
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = K₁ * W.X i ^ (-((m + ⌈c.C₁ * c.C * c.R⌉₊ : ℕ) : ℝ)) * b := ⟨_, rfl⟩
  have hε : 0 ≤ ε := by
    rw [hε_def]; exact mul_nonneg (mul_nonneg hK₁.le (Real.rpow_nonneg hX0 _)) hb0
  have hfin : ∀ k, {π : Fin k → B.Form | (∀ a, W.Pool c i (π a)) ∧ ∑ a, B.rank (π a) ≤ c.R}.Finite := fun k =>
    (Set.Finite.pi (t := fun _ : Fin k => {π | B.rank π ≤ c.R ∧ B.cond π ≤ W.H c i}) (fun _ => hfinP)).subset
      (fun π hπ => by
        simp only [Set.mem_pi, Set.mem_univ, true_implies]
        exact fun a => hπ.1 a)
  have hper : ∀ k (π : Fin k → B.Form), π ∈ {π : Fin k → B.Form | (∀ a, W.Pool c i (π a)) ∧ ∑ a, B.rank (π a) ≤ c.R} →
      ‖Ist W c i (fun l => Φ (l.flatMap kindPointMembers)) π ∅ (fun _ => none) - ∑ mt, if Matching W c i M π mt then
        Ist W c i (fun l => Φ (l.flatMap kindPointMembers)) π (Finset.univ.filter (π · ∈ M)) mt else 0‖ ≤ ((k : ℝ) + 2) ^ k * ε :=
    fun k π hπ => per_pi hCh _ π ε hε (fun S mt bb h1 h2 h3 h4 => by
      rw [hε_def]; exact hst' k π hπ.1 hπ.2 S mt h1 bb h2 h3 h4)
  have e : ∀ k (f : (Fin k → B.Form) → ℂ), (∑ᶠ (π : Fin k → B.Form) (_ : (∀ a, W.Pool c i (π a)) ∧
      ∑ a, B.rank (π a) ≤ c.R), f π) = ∑ π ∈ (hfin k).toFinset, f π := fun k f => fs_eq f (hfin k)
  unfold TowerWithFamilies.nu nuM
  simp only [e, Finset.mul_sum]
  simp (config := {contextual := true}) only [cfg_fin hCh]
  simp only [nu_term Φ hPerm]
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le (E := ℂ) _ _).trans ?_
  have hY : 0 ≤ ((c.R : ℝ) + 2) ^ c.R * ε := mul_nonneg (by positivity) hε
  refine (Finset.sum_le_sum (g := fun k => ((hfin k).toFinset.card : ℝ) * (((c.R : ℝ) + 2) ^ c.R * ε))
    fun k hk => ?_).trans ?_
  · rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le (E := ℂ) _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun π hπ => ?_
    rw [← Finset.mul_sum, ← mul_sub, norm_mul]
    have hk' : k ≤ c.R := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h1 : ‖((k.factorial : ℂ))⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      refine inv_le_one_of_one_le₀ ?_
      rw [Complex.norm_natCast]
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)
    have h2 := hper k π ((hfin k).mem_toFinset.1 hπ)
    have h3 : ((k : ℝ) + 2) ^ k ≤ ((c.R : ℝ) + 2) ^ c.R := by
      have hkR : (k : ℝ) ≤ c.R := by exact_mod_cast hk'
      exact (pow_le_pow_left₀ (by positivity) (by linarith) k).trans (pow_le_pow_right₀ (by linarith) hk')
    calc ‖((k.factorial : ℂ))⁻¹‖ * _ ≤ 1 * (((k : ℝ) + 2) ^ k * ε) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ ≤ ((c.R : ℝ) + 2) ^ c.R * ε := by rw [one_mul]; exact mul_le_mul_of_nonneg_right h3 hε
  have hC0 : 0 ≤ c.C := by linarith [hAx.A1.2.2.1]
  have hHT : W.H c i = W.T i ^ c.C₁ := rfl
  have hHC : 1 ≤ W.H c i ^ c.C := Real.one_le_rpow hH hC0
  have hcard : ∀ k ≤ c.R, ((hfin k).toFinset.card : ℝ) ≤ (1 + |Kc|) ^ c.R * ((W.T i ^ c.C₁) ^ c.C) ^ c.R := by
    intro k hk
    have hsub : (hfin k).toFinset ⊆ Fintype.piFinset (fun _ : Fin k => hfinP.toFinset) := by
      intro π hπ
      rw [Fintype.mem_piFinset]
      intro a
      rw [Set.Finite.mem_toFinset] at hπ ⊢
      exact hπ.1 a
    have h1 : ((hfin k).toFinset.card : ℝ) ≤ (hfinP.toFinset.card : ℝ) ^ k := by
      have := Finset.card_le_card hsub
      rw [Fintype.card_piFinset] at this
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have h2 : (hfinP.toFinset.card : ℝ) ≤ (1 + |Kc|) * (W.T i ^ c.C₁) ^ c.C := by
      rw [← Set.ncard_eq_toFinset_card _ hfinP]
      refine hcardP.trans ?_
      rw [← hHT]
      nlinarith [le_abs_self Kc, abs_nonneg Kc]
    have hA1 : 1 ≤ (1 + |Kc|) * (W.T i ^ c.C₁) ^ c.C := by
      rw [← hHT]; nlinarith [abs_nonneg Kc]
    calc ((hfin k).toFinset.card : ℝ) ≤ (hfinP.toFinset.card : ℝ) ^ k := h1
      _ ≤ ((1 + |Kc|) * (W.T i ^ c.C₁) ^ c.C) ^ k := pow_le_pow_left₀ (by positivity) h2 k
      _ ≤ ((1 + |Kc|) * (W.T i ^ c.C₁) ^ c.C) ^ c.R := pow_le_pow_right₀ hA1 hk
      _ = _ := mul_pow _ _ _
  calc ∑ k ∈ Finset.range (c.R + 1), ((hfin k).toFinset.card : ℝ) * (((c.R : ℝ) + 2) ^ c.R * ε)
      ≤ ∑ k ∈ Finset.range (c.R + 1), ((1 + |Kc|) ^ c.R * ((W.T i ^ c.C₁) ^ c.C) ^ c.R) * (((c.R : ℝ) + 2) ^ c.R * ε) :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hcard k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) hY
    _ = ((c.R : ℝ) + 1) * ((1 + |Kc|) ^ c.R * ((W.T i ^ c.C₁) ^ c.C) ^ c.R) * (((c.R : ℝ) + 2) ^ c.R * ε) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ _ := by
      rw [hε_def]
      have hfb := fin_bound (W.T i) c.C₁ c.C W.N c.R ⌈c.C₁ * c.C * c.R⌉₊ m (by linarith) (by unfold TowerWithFamilies.N; omega)
        (Nat.le_ceil _)
      have hXe : W.X i = W.T i ^ W.N := rfl
      rw [hXe]
      have hP : 0 ≤ ((c.R : ℝ) + 1) * ((c.R : ℝ) + 2) ^ c.R * (1 + |Kc|) ^ c.R * K₁ * b :=
        mul_nonneg (mul_nonneg (by positivity) hK₁.le) hb0
      calc _ = (((c.R : ℝ) + 1) * ((c.R : ℝ) + 2) ^ c.R * (1 + |Kc|) ^ c.R * K₁ * b) *
            (((W.T i ^ c.C₁) ^ c.C) ^ c.R * (W.T i ^ W.N) ^ (-((m + ⌈c.C₁ * c.C * c.R⌉₊ : ℕ) : ℝ))) := by ring
        _ ≤ (((c.R : ℝ) + 1) * ((c.R : ℝ) + 2) ^ c.R * (1 + |Kc|) ^ c.R * K₁ * b) * (W.T i ^ W.N) ^ (-(m : ℝ)) :=
          mul_le_mul_of_nonneg_left hfb hP
        _ = _ := by ring
