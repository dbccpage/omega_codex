import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.FamilyCount
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.SliceSpectralMeasureAssembly
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places

theorem q_one_le {k : Fld} [NumberField k] (w : RamanujanSelberg.Pl k) : 1 ≤ RamanujanSelberg.q w := by
  have h : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [_root_.Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  have h1 : 1 ≤ Ideal.absNorm w.asIdeal := Nat.one_le_iff_ne_zero.mpr h
  unfold RamanujanSelberg.q
  exact_mod_cast h1

theorem T_one_le {k : Fld} [NumberField k] [IsCMField k] (Tw : Tower k) (e : ℕ) : 1 ≤ Tw.T e := by
  unfold Tower.T
  exact Finset.prod_induction _ (fun x => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
    (fun w _ => one_le_pow₀ (q_one_le w))

theorem len_one_le {k : Fld} [NumberField k] [IsCMField k] (μ : (places k).P →₀ ℕ) : 1 ≤ len μ := by
  unfold len Finsupp.prod
  apply Nat.one_le_iff_ne_zero.mpr
  rw [Finset.prod_ne_zero_iff]
  intro p _
  apply pow_ne_zero
  unfold nm
  apply pow_ne_zero
  show Ideal.absNorm (pl p).1.asIdeal ≠ 0
  rw [_root_.Ne, Ideal.absNorm_eq_zero_iff]; exact (pl p).1.ne_bot

theorem sobolev_anti_order {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ} (Z : Fix k r) {j j' : ℕ} {B : ℝ}
    {w : RamanujanSelberg.G k r → ℂ} (hj : j' ≤ j) (h : Z.Sob j B w) : Z.Sob j' B w := fun l hl =>
  let h' := h l (hl.trans hj); ⟨h'.1, h'.2.1, fun hlt => h'.2.2 (lt_of_lt_of_le hlt hj)⟩

theorem size_mono {k : Fld} [NumberField k] [IsCMField k] {g : GlobalChoices k} {N : ℕ} {Φ : RamanujanSelberg.G k N → ℂ} {B B' : ℝ} {L : ℕ}
    {y y' : ℕ → ℝ} (h : Size g Φ B L y) (hB : B ≤ B') (hy : ∀ r, y r ≤ y' r) : Size g Φ B' L y' :=
  ⟨h.pos, fun s hs => (h.sup s hs).trans hB, h.lev, h.supp,
    fun s hs h0 r hr h1 h2 h3 T hT1 hT2 => (h.minor s hs h0 r hr h1 h2 h3 T hT1 hT2).trans (hy r)⟩

theorem pure_inv {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k}
    {i : ArtinGalois.PW.Fam Tw} {f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ} {Φ : RamanujanSelberg.G k (2 * n + 1) → ℂ}
    (h : Pure T Tw n gc g i f Φ) : ∀ s s' : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → g.InAdelicSymmetricSpace s' → (∀ w, cpt w s = cpt w s') →
      Φ s = Φ s' := by
  obtain ⟨Φs, Φi, hp, -⟩ := h
  intro s s' hs hs' hc
  rw [hp s hs, hp s' hs']
  simp only [hc]

theorem num_bd {A K₁ B' Lv C₁ Xl len Tv e N OD Ob M : ℝ} (hC₁ : 1 ≤ C₁) (hXl : 1 ≤ Xl) (hlen : 1 ≤ len)
    (hTv : 1 ≤ Tv) (he : 0 ≤ e) (hN : 0 ≤ N) (hOD : 0 ≤ OD) (hOb : 0 ≤ Ob) (hM : 0 ≤ M) (hTe : Tv ^ e ≤ Xl ^ N)
    (hB' : B' = C₁ * Xl ^ Ob) (hLv1 : 1 ≤ Lv) (hLv : Lv ≤ B') (hA0 : 0 ≤ A) (hA : A ≤ K₁ * B') :
    2 ^ (2 * OD + 1) * A ^ 2 * Lv ^ (2 * OD) * max 1 (C₁ * len * Tv ^ (-e))⁻¹ ^ (2 * OD) * (C₁ * len * Tv ^ (-e)) ^ M ≤
      (2 ^ (2 * OD + 1) * K₁ ^ 2 * C₁ ^ 2 * C₁ ^ (2 * OD) * C₁ ^ M) * Xl ^ (2 * Ob + 2 * Ob * OD + 2 * N * OD) *
        (len * Tv ^ (-e)) ^ M := by
  have hTe1 : 1 ≤ Tv ^ e := Real.one_le_rpow hTv he
  have hTv0 : 0 < Tv := by linarith
  have hC0 : 0 < C₁ := by linarith
  have hl0 : 0 < len := by linarith
  have hX0 : 0 < Xl := by linarith
  have hyinv : max 1 (C₁ * len * Tv ^ (-e))⁻¹ ≤ Xl ^ N := by
    apply max_le (le_trans hTe1 hTe)
    have h1 : (C₁ * len * Tv ^ (-e))⁻¹ = Tv ^ e / (C₁ * len) := by
      rw [Real.rpow_neg hTv0.le]; field_simp
    rw [h1]
    have h2 : 1 ≤ C₁ * len := one_le_mul_of_one_le_of_one_le hC₁ hlen
    calc Tv ^ e / (C₁ * len) ≤ Tv ^ e := div_le_self (by positivity) h2
      _ ≤ _ := hTe
  have h1 : max 1 (C₁ * len * Tv ^ (-e))⁻¹ ^ (2 * OD) ≤ Xl ^ (2 * N * OD) := by
    calc _ ≤ (Xl ^ N) ^ (2 * OD) := Real.rpow_le_rpow (by positivity) hyinv (by linarith)
      _ = _ := by rw [← Real.rpow_mul hX0.le]; ring_nf
  have h2 : Lv ^ (2 * OD) ≤ C₁ ^ (2 * OD) * Xl ^ (2 * Ob * OD) := by
    calc _ ≤ B' ^ (2 * OD) := Real.rpow_le_rpow (by linarith) hLv (by linarith)
      _ = _ := by rw [hB', Real.mul_rpow hC0.le (by positivity), ← Real.rpow_mul hX0.le]; ring_nf
  have h3 : A ^ 2 ≤ K₁ ^ 2 * C₁ ^ 2 * Xl ^ (2 * Ob) := by
    calc A ^ 2 ≤ (K₁ * B') ^ 2 := pow_le_pow_left₀ hA0 hA 2
      _ = _ := by
        rw [hB', mul_pow, mul_pow, ← Real.rpow_natCast (Xl ^ Ob) 2, ← Real.rpow_mul hX0.le]; push_cast; ring_nf
  have h4 : (C₁ * len * Tv ^ (-e)) ^ M = C₁ ^ M * (len * Tv ^ (-e)) ^ M := by
    rw [show C₁ * len * Tv ^ (-e) = C₁ * (len * Tv ^ (-e)) by ring]
    exact Real.mul_rpow hC0.le (by positivity)
  have hXa : Xl ^ (2 * Ob + 2 * Ob * OD + 2 * N * OD) = Xl ^ (2 * Ob) * Xl ^ (2 * Ob * OD) * Xl ^ (2 * N * OD) := by
    rw [Real.rpow_add hX0, Real.rpow_add hX0]
  rw [h4, hXa]
  have hL0 : 0 ≤ Lv ^ (2 * OD) := by positivity
  have hm0 : 0 ≤ max 1 (C₁ * len * Tv ^ (-e))⁻¹ ^ (2 * OD) := by positivity
  have hZ0 : 0 ≤ C₁ ^ M * (len * Tv ^ (-e)) ^ M := by positivity
  calc 2 ^ (2 * OD + 1) * A ^ 2 * Lv ^ (2 * OD) * max 1 (C₁ * len * Tv ^ (-e))⁻¹ ^ (2 * OD) *
        (C₁ ^ M * (len * Tv ^ (-e)) ^ M)
      ≤ 2 ^ (2 * OD + 1) * (K₁ ^ 2 * C₁ ^ 2 * Xl ^ (2 * Ob)) * (C₁ ^ (2 * OD) * Xl ^ (2 * Ob * OD)) *
          Xl ^ (2 * N * OD) * (C₁ ^ M * (len * Tv ^ (-e)) ^ M) := by
        apply mul_le_mul_of_nonneg_right _ hZ0
        apply mul_le_mul _ h1 hm0 (by positivity)
        apply mul_le_mul _ h2 hL0 (by positivity)
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

theorem slice_bd {ν : ENNReal} {Cr Ca C B' Lv m Q M O₁ OD : ℝ} {L' rf nf : ℕ}
    (hν : ν ≤ ENNReal.ofReal (Cr * (L' : ℝ) ^ Cr * (C * B' * (Lv * m) ^ O₁ * Q ^ (-M))))
    (hL'0 : 0 < L') (hL' : (L' : ℝ) ≤ C * (Lv * m) ^ O₁) (hLv : 1 ≤ Lv) (hm : 1 ≤ m) (hCr : Cr ≤ Ca)
    (hCa : 0 ≤ Ca) (hB' : 1 ≤ B') (hQ : 0 < Q) (hOD : O₁ * Ca + O₁ ≤ OD) (hrf : rf ≤ nf) :
    (rf.factorial : ENNReal) * ν ≤ ENNReal.ofReal (((nf.factorial : ℝ) + 1) * (Ca + 1) * (|C| + 1) ^ Ca * (|C| + 1) *
      B' * (Lv * m) ^ OD * Q ^ (-M)) := by
  have hP : 1 ≤ Lv * m := one_le_mul_of_one_le_of_one_le hLv hm
  have hPpos : 0 < Lv * m := by linarith
  have hL1 : (1 : ℝ) ≤ L' := by exact_mod_cast hL'0
  have hCpos : 0 < C := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h (Real.rpow_pos_of_pos hPpos O₁).le
    linarith
  have hCa1 : 0 < Ca + 1 := by linarith
  have hAC : 0 < |C| + 1 := by positivity
  have hX1 : Cr * (L' : ℝ) ^ Cr ≤ (Ca + 1) * (L' : ℝ) ^ Ca := by
    rcases le_or_gt Cr 0 with h | h
    · have h1 : Cr * (L' : ℝ) ^ Cr ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
      have h2 : 0 ≤ (Ca + 1) * (L' : ℝ) ^ Ca := mul_nonneg hCa1.le (by positivity)
      linarith
    · exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hL1 hCr) (by positivity) hCa1.le
  have hX2 : (L' : ℝ) ^ Ca ≤ (|C| + 1) ^ Ca * (Lv * m) ^ (O₁ * Ca) := by
    calc (L' : ℝ) ^ Ca ≤ (C * (Lv * m) ^ O₁) ^ Ca := Real.rpow_le_rpow (by positivity) hL' hCa
      _ = C ^ Ca * (Lv * m) ^ (O₁ * Ca) := by
          rw [Real.mul_rpow hCpos.le (by positivity), ← Real.rpow_mul hPpos.le]
      _ ≤ (|C| + 1) ^ Ca * (Lv * m) ^ (O₁ * Ca) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hCpos.le (by linarith [le_abs_self C]) hCa) (by positivity)
  have hX3 : (Lv * m) ^ (O₁ * Ca) * (Lv * m) ^ O₁ ≤ (Lv * m) ^ OD := by
    rw [← Real.rpow_add hPpos]; exact Real.rpow_le_rpow_of_exponent_le hP hOD
  have hB0 : 0 ≤ C * B' * (Lv * m) ^ O₁ * Q ^ (-M) := by
    have := Real.rpow_pos_of_pos hQ (-M)
    have := Real.rpow_pos_of_pos hPpos O₁
    have : 0 ≤ B' := by linarith
    positivity
  have h12 : Cr * (L' : ℝ) ^ Cr ≤ (Ca + 1) * ((|C| + 1) ^ Ca * (Lv * m) ^ (O₁ * Ca)) :=
    hX1.trans (mul_le_mul_of_nonneg_left hX2 hCa1.le)
  have hQM : 0 < Q ^ (-M) := Real.rpow_pos_of_pos hQ _
  have hmain : Cr * (L' : ℝ) ^ Cr * (C * B' * (Lv * m) ^ O₁ * Q ^ (-M)) ≤
      (Ca + 1) * (|C| + 1) ^ Ca * (|C| + 1) * B' * (Lv * m) ^ OD * Q ^ (-M) := by
    calc _ ≤ (Ca + 1) * ((|C| + 1) ^ Ca * (Lv * m) ^ (O₁ * Ca)) * (C * B' * (Lv * m) ^ O₁ * Q ^ (-M)) :=
          mul_le_mul_of_nonneg_right h12 hB0
      _ = ((Ca + 1) * (|C| + 1) ^ Ca * B' * Q ^ (-M)) * (C * ((Lv * m) ^ (O₁ * Ca) * (Lv * m) ^ O₁)) := by ring
      _ ≤ ((Ca + 1) * (|C| + 1) ^ Ca * B' * Q ^ (-M)) * ((|C| + 1) * (Lv * m) ^ OD) := by
          apply mul_le_mul_of_nonneg_left _ (by have : 0 ≤ B' := by linarith
                                                positivity)
          exact mul_le_mul (by linarith [le_abs_self C]) hX3 (by positivity) hAC.le
      _ = _ := by ring
  have hY0 : 0 ≤ (Ca + 1) * (|C| + 1) ^ Ca * (|C| + 1) * B' * (Lv * m) ^ OD * Q ^ (-M) := by
    have : 0 ≤ B' := by linarith
    positivity
  have hrf' : (rf.factorial : ℝ) ≤ (nf.factorial : ℝ) + 1 := by
    have : rf.factorial ≤ nf.factorial := Nat.factorial_le hrf
    have : (rf.factorial : ℝ) ≤ nf.factorial := by exact_mod_cast this
    linarith
  calc (rf.factorial : ENNReal) * ν ≤ (rf.factorial : ENNReal) *
        ENNReal.ofReal ((Ca + 1) * (|C| + 1) ^ Ca * (|C| + 1) * B' * (Lv * m) ^ OD * Q ^ (-M)) := by
        gcongr; exact hν.trans (ENNReal.ofReal_le_ofReal hmain)
    _ = ENNReal.ofReal ((rf.factorial : ℝ) * ((Ca + 1) * (|C| + 1) ^ Ca * (|C| + 1) * B' * (Lv * m) ^ OD * Q ^ (-M))) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg rf.factorial), ENNReal.ofReal_natCast]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        calc _ ≤ ((nf.factorial : ℝ) + 1) * ((Ca + 1) * (|C| + 1) ^ Ca * (|C| + 1) * B' * (Lv * m) ^ OD * Q ^ (-M)) :=
              mul_le_mul_of_nonneg_right hrf' hY0
          _ = _ := by ring
end ArtinGaloisProofs.SliceSpectralMeasureAssembly
