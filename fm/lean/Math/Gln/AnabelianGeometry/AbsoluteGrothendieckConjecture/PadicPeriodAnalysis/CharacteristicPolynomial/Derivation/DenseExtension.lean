import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.GaussField.TateCompleteness

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries Filter Topology

noncomputable section

section Aux

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] {m : ℕ}

theorem isRestricted_unitRadius_sub {a b : MvPowerSeries (Fin m) F} (ha : IsRestricted (fun _ => (1 : ℝ)) a)
    (hb : IsRestricted (fun _ => (1 : ℝ)) b) : IsRestricted (fun _ => (1 : ℝ)) (a - b) :=
  (MvPowerSeries.IsRestricted.subring (R := F) (fun _ : Fin m => (1 : ℝ))).sub_mem ha hb

theorem isRestricted_unitRadius_add {a b : MvPowerSeries (Fin m) F} (ha : IsRestricted (fun _ => (1 : ℝ)) a)
    (hb : IsRestricted (fun _ => (1 : ℝ)) b) : IsRestricted (fun _ => (1 : ℝ)) (a + b) :=
  (MvPowerSeries.IsRestricted.subring (R := F) (fun _ : Fin m => (1 : ℝ))).add_mem ha hb

theorem isRestricted_unitRadius_mul {a b : MvPowerSeries (Fin m) F} (ha : IsRestricted (fun _ => (1 : ℝ)) a)
    (hb : IsRestricted (fun _ => (1 : ℝ)) b) : IsRestricted (fun _ => (1 : ℝ)) (a * b) :=
  isRestricted.mul _ ha hb

theorem isRestricted_one_C (a : F) : IsRestricted (fun _ : Fin m => (1 : ℝ)) (C a : MvPowerSeries (Fin m) F) :=
  isRestricted_C _ a

theorem unitRadius_gaussNorm_sub_le_max {a b : MvPowerSeries (Fin m) F} (ha : IsRestricted (fun _ => (1 : ℝ)) a)
    (hb : IsRestricted (fun _ => (1 : ℝ)) b) :
    polyradiusGaussNorm (fun _ => (1 : ℝ)) (a - b) ≤
      max (polyradiusGaussNorm (fun _ => (1 : ℝ)) a) (polyradiusGaussNorm (fun _ => (1 : ℝ)) b) := by
  have hnb : IsRestricted (fun _ => (1 : ℝ)) (-b) :=
    (MvPowerSeries.IsRestricted.subring (R := F) (fun _ : Fin m => (1 : ℝ))).neg_mem hb
  rw [sub_eq_add_neg]
  have hn : polyradiusGaussNorm (fun _ : Fin m => (1 : ℝ)) (-b) = polyradiusGaussNorm (fun _ : Fin m => (1 : ℝ)) b :=
    MvPowerSeries.gaussNorm_neg _ _ (fun x => norm_neg x) b
  rw [← hn]
  exact polyradiusGaussNorm_add_le_max (fun _ => one_pos) ha hnb

theorem unitRadius_gaussNorm_add_le_max {a b : MvPowerSeries (Fin m) F} (ha : IsRestricted (fun _ => (1 : ℝ)) a)
    (hb : IsRestricted (fun _ => (1 : ℝ)) b) :
    polyradiusGaussNorm (fun _ => (1 : ℝ)) (a + b) ≤
      max (polyradiusGaussNorm (fun _ => (1 : ℝ)) a) (polyradiusGaussNorm (fun _ => (1 : ℝ)) b) :=
  polyradiusGaussNorm_add_le_max (fun _ => one_pos) ha hb

theorem gaussNorm_one_C_mul (a : F) {w : MvPowerSeries (Fin m) F} (hw : IsRestricted (fun _ => (1 : ℝ)) w) :
    polyradiusGaussNorm (fun _ => (1 : ℝ)) (C a * w) = ‖a‖ * polyradiusGaussNorm (fun _ => (1 : ℝ)) w := by
  rw [polyradiusGaussNorm_mul (fun _ => one_pos) (isRestricted_one_C a) hw, polyradiusGaussNorm_C]

theorem G_mulC (a : F) {w : MvPowerSeries (Fin m) F} (hw : IsRestricted (fun _ => (1 : ℝ)) w) :
    polyradiusGaussNorm (fun _ => (1 : ℝ)) (w * C a) = polyradiusGaussNorm (fun _ => (1 : ℝ)) w * ‖a‖ := by
  rw [polyradiusGaussNorm_mul (fun _ => one_pos) hw (isRestricted_one_C a), polyradiusGaussNorm_C]

theorem eq_zero_of_forall_unitRadius_gaussNorm_le {w : MvPowerSeries (Fin m) F} (hw : IsRestricted (fun _ => (1 : ℝ)) w)
    (h : ∀ δ > 0, polyradiusGaussNorm (fun _ => (1 : ℝ)) w ≤ δ) : w = 0 := by
  refine (polyradiusGaussNorm_eq_zero_iff (fun _ => one_pos) hw).mp (le_antisymm ?_ (polyradiusGaussNorm_nonneg _ _))
  by_contra hc
  push_neg at hc
  have := h _ (half_pos hc)
  linarith

theorem le_of_forall_pos_le_max {a b : ℝ} (hb : 0 ≤ b) (h : ∀ δ > 0, a ≤ max δ b) : a ≤ b := by
  by_contra hc
  push_neg at hc
  have hδ : 0 < (a - b) / 2 := by linarith
  have := h _ hδ
  rcases le_total ((a - b) / 2) b with hle | hle
  · rw [max_eq_right hle] at this; linarith
  · rw [max_eq_left hle] at this; linarith

end Aux

def derivationExtendsFromDense : Prop :=
  ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    (K : Type) [NormedField K] (j : K →+* F), (∀ x, ‖j x‖ = ‖x‖) → DenseRange j →
    ∀ (m : ℕ) (d₀ : K →+ MvPowerSeries (Fin m) F) (ε0 : ℝ), 0 ≤ ε0 →
    (∀ x, IsRestricted (fun _ => (1 : ℝ)) (d₀ x)) →
    (∀ x, polyradiusGaussNorm (fun _ => (1 : ℝ)) (d₀ x) ≤ ε0 * ‖x‖) →
    (∀ x y, d₀ (x * y) = d₀ x * C (j y) + C (j x) * d₀ y) →
    ∃ d : F →+ MvPowerSeries (Fin m) F, (∀ y, IsRestricted (fun _ => (1 : ℝ)) (d y)) ∧
      (∀ y, polyradiusGaussNorm (fun _ => (1 : ℝ)) (d y) ≤ ε0 * ‖y‖) ∧
      (∀ y z, d (y * z) = d y * C z + C y * d z) ∧ ∀ x, d (j x) = d₀ x

theorem derivationExtendsFromDense_thm : derivationExtendsFromDense := by
  intro F _ _ _ K _ j hj hjd m d₀ ε0 hε0 hR hG hL
  have hε1 : 0 < ε0 + 1 := by linarith
  have hP : ∀ y : F, ∃ h, IsRestricted (fun _ => (1 : ℝ)) h ∧
      ∀ x, polyradiusGaussNorm (fun _ => (1 : ℝ)) (h - d₀ x) ≤ ε0 * ‖y - j x‖ := by
    intro y
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hjd y)
    choose x hx using hu
    have hcau := Metric.cauchySeq_iff.mp hlim.cauchySeq
    have hC : ∀ ε > 0, ∃ N, ∀ p ≥ N, ∀ q ≥ N,
        polyradiusGaussNorm (fun _ => (1 : ℝ)) (d₀ (x p) - d₀ (x q)) ≤ ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := hcau (ε / (ε0 + 1)) (div_pos hε hε1)
      refine ⟨N, fun p hp q hq => ?_⟩
      rw [← map_sub]
      refine (hG _).trans ?_
      have h1 : ‖x p - x q‖ < ε / (ε0 + 1) := by
        rw [← hj, map_sub, hx, hx, ← dist_eq_norm]; exact hN p hp q hq
      calc ε0 * ‖x p - x q‖ ≤ (ε0 + 1) * (ε / (ε0 + 1)) :=
            mul_le_mul (by linarith) h1.le (norm_nonneg _) hε1.le
        _ = ε := by field_simp
    obtain ⟨h, hhR, hconv⟩ := tateGaussNormComplete_thm F m (fun n => d₀ (x n)) (fun n => hR _) hC
    refine ⟨h, hhR, fun x0 => le_of_forall_pos_le_max (mul_nonneg hε0 (norm_nonneg _)) fun δ hδ => ?_⟩
    obtain ⟨N1, hN1⟩ := hconv δ hδ
    obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hlim (δ / (ε0 + 1)) (div_pos hδ hε1)
    have hp1 := hN1 (max N1 N2) (le_max_left _ _)
    have hp2 : ‖j (x (max N1 N2)) - y‖ < δ / (ε0 + 1) := by
      rw [hx, ← dist_eq_norm]; exact hN2 _ (le_max_right _ _)
    set p := max N1 N2
    have heq : h - d₀ x0 = d₀ (x p - x0) - (d₀ (x p) - h) := by rw [map_sub]; ring
    rw [heq]
    refine (unitRadius_gaussNorm_sub_le_max (hR _) (isRestricted_unitRadius_sub (hR _) hhR)).trans (max_le ?_ (le_max_of_le_left hp1))
    refine (hG _).trans ?_
    have hn : ‖x p - x0‖ ≤ max ‖j (x p) - y‖ ‖y - j x0‖ := by
      rw [← hj, map_sub]
      have : j (x p) - j x0 = (j (x p) - y) + (y - j x0) := by ring
      rw [this]; exact IsUltrametricDist.norm_add_le_max _ _
    rcases le_total ‖j (x p) - y‖ ‖y - j x0‖ with hle | hle
    · rw [max_eq_right hle] at hn
      exact le_max_of_le_right (mul_le_mul_of_nonneg_left hn hε0)
    · rw [max_eq_left hle] at hn
      refine le_max_of_le_left ?_
      calc ε0 * ‖x p - x0‖ ≤ (ε0 + 1) * (δ / (ε0 + 1)) :=
            mul_le_mul (by linarith) (hn.trans hp2.le) (norm_nonneg _) hε1.le
        _ = δ := by field_simp
  choose dd hddR hddP using hP
  have happ : ∀ (y : F) (η : ℝ), 0 < η → ∃ x, ‖y - j x‖ < η := fun y η hη => by
    obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp hjd y η hη
    exact ⟨x, by rw [← dist_eq_norm]; exact hx⟩
  have hddj : ∀ x, dd (j x) = d₀ x := fun x => by
    have h0 := hddP (j x) x
    rw [sub_self, norm_zero, mul_zero] at h0
    exact sub_eq_zero.mp (eq_zero_of_forall_unitRadius_gaussNorm_le (isRestricted_unitRadius_sub (hddR _) (hR _)) fun δ hδ => h0.trans hδ.le)
  have hddG : ∀ y, polyradiusGaussNorm (fun _ => (1 : ℝ)) (dd y) ≤ ε0 * ‖y‖ := fun y => by
    have h0 := hddP y 0
    rwa [map_zero, map_zero, sub_zero, sub_zero] at h0
  have hadd : ∀ y z, dd (y + z) = dd y + dd z := by
    intro y z
    have hw : IsRestricted (fun _ => (1 : ℝ)) (dd (y + z) - dd y - dd z) :=
      isRestricted_unitRadius_sub (isRestricted_unitRadius_sub (hddR _) (hddR _)) (hddR _)
    suffices hz : dd (y + z) - dd y - dd z = 0 by rw [sub_sub, sub_eq_zero] at hz; exact hz
    refine eq_zero_of_forall_unitRadius_gaussNorm_le hw fun δ hδ => ?_
    obtain ⟨x1, hx1⟩ := happ y (δ / (ε0 + 1)) (div_pos hδ hε1)
    obtain ⟨x2, hx2⟩ := happ z (δ / (ε0 + 1)) (div_pos hδ hε1)
    have heq : dd (y + z) - dd y - dd z =
        (dd (y + z) - d₀ (x1 + x2)) - (dd y - d₀ x1) - (dd z - d₀ x2) := by rw [map_add]; ring
    have hsm : ∀ w : F, ‖w‖ < δ / (ε0 + 1) → ε0 * ‖w‖ ≤ δ := fun w hw =>
      calc ε0 * ‖w‖ ≤ (ε0 + 1) * (δ / (ε0 + 1)) :=
            mul_le_mul (by linarith) hw.le (norm_nonneg _) hε1.le
        _ = δ := by field_simp
    have h3 : ‖y + z - j (x1 + x2)‖ < δ / (ε0 + 1) := by
      have : y + z - j (x1 + x2) = (y - j x1) + (z - j x2) := by rw [map_add]; ring
      rw [this]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx1 hx2)
    rw [heq]
    refine (unitRadius_gaussNorm_sub_le_max (isRestricted_unitRadius_sub (isRestricted_unitRadius_sub (hddR _) (hR _)) (isRestricted_unitRadius_sub (hddR _) (hR _)))
      (isRestricted_unitRadius_sub (hddR _) (hR _))).trans (max_le ((unitRadius_gaussNorm_sub_le_max (isRestricted_unitRadius_sub (hddR _) (hR _))
      (isRestricted_unitRadius_sub (hddR _) (hR _))).trans (max_le ?_ ?_)) ?_)
    · exact (hddP _ _).trans (hsm _ h3)
    · exact (hddP _ _).trans (hsm _ hx1)
    · exact (hddP _ _).trans (hsm _ hx2)
  let d : F →+ MvPowerSeries (Fin m) F :=
    { toFun := dd
      map_zero' := by rw [← map_zero j, hddj, map_zero]
      map_add' := hadd }
  refine ⟨d, hddR, hddG, fun y z => ?_, hddj⟩
  change dd (y * z) = dd y * C z + C y * dd z
  have hw : IsRestricted (fun _ => (1 : ℝ)) (dd (y * z) - dd y * C z - C y * dd z) :=
    isRestricted_unitRadius_sub (isRestricted_unitRadius_sub (hddR _) (isRestricted_unitRadius_mul (hddR _) (isRestricted_one_C _)))
      (isRestricted_unitRadius_mul (isRestricted_one_C _) (hddR _))
  suffices hz : dd (y * z) - dd y * C z - C y * dd z = 0 by
    rw [sub_sub, sub_eq_zero] at hz; exact hz
  refine eq_zero_of_forall_unitRadius_gaussNorm_le hw fun δ hδ => ?_
  set M : ℝ := (ε0 + 1) * (‖y‖ + 1) * (‖z‖ + 1) with hM
  have hM0 : 0 < M := by positivity
  set η : ℝ := min 1 (δ / M) with hη
  have hη0 : 0 < η := lt_min one_pos (div_pos hδ hM0)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηM : η * M ≤ δ := by
    have := min_le_right 1 (δ / M)
    calc η * M ≤ δ / M * M := mul_le_mul_of_nonneg_right this hM0.le
      _ = δ := by field_simp
  obtain ⟨x1, hx1⟩ := happ y η hη0
  obtain ⟨x2, hx2⟩ := happ z η hη0
  have hx1n : ‖x1‖ ≤ ‖y‖ + 1 := by
    rw [← hj]
    have : j x1 = y - (y - j x1) := by ring
    rw [this]
    have := norm_sub_le y (y - j x1)
    linarith [hx1.le]
  have hx2n : ‖x2‖ ≤ ‖z‖ + 1 := by
    rw [← hj]
    have : j x2 = z - (z - j x2) := by ring
    rw [this]
    have := norm_sub_le z (z - j x2)
    linarith [hx2.le]
  have heq : dd (y * z) - dd y * C z - C y * dd z =
      (dd (y * z) - d₀ (x1 * x2)) - ((dd y - d₀ x1) * C z + d₀ x1 * C (z - j x2)) -
        (C (y - j x1) * dd z + C (j x1) * (dd z - d₀ x2)) := by
    rw [hL, map_sub, map_sub]; ring
  rw [heq]
  have hy0 := norm_nonneg y
  have hz0 := norm_nonneg z
  have norms_le_uniformBound : ∀ a b : ℝ, 0 ≤ a → a ≤ η → 0 ≤ b → b ≤ (‖y‖ + 1) * (‖z‖ + 1) →
      ε0 * (a * b) ≤ δ ∧ a * (ε0 * b) ≤ δ := by
    intro a b ha hae hb hbb
    have h1 : ε0 * (a * b) ≤ η * M := by
      rw [hM]
      calc ε0 * (a * b) ≤ (ε0 + 1) * (η * ((‖y‖ + 1) * (‖z‖ + 1))) := by
            apply mul_le_mul (by linarith) (mul_le_mul hae hbb hb hη0.le) (by positivity) hε1.le
        _ = η * ((ε0 + 1) * (‖y‖ + 1) * (‖z‖ + 1)) := by ring
    exact ⟨h1.trans hηM, by nlinarith [h1, hηM]⟩
  have hRa := isRestricted_unitRadius_sub (hddR (y * z)) (hR (x1 * x2))
  have hRb1 := isRestricted_unitRadius_mul (isRestricted_unitRadius_sub (hddR y) (hR x1)) (isRestricted_one_C (m := m) z)
  have hRb2 := isRestricted_unitRadius_mul (hR x1) (isRestricted_one_C (m := m) (z - j x2))
  have hRc1 := isRestricted_unitRadius_mul (isRestricted_one_C (m := m) (y - j x1)) (hddR z)
  have hRc2 := isRestricted_unitRadius_mul (isRestricted_one_C (m := m) (j x1)) (isRestricted_unitRadius_sub (hddR z) (hR x2))
  refine (unitRadius_gaussNorm_sub_le_max (isRestricted_unitRadius_sub hRa (isRestricted_unitRadius_add hRb1 hRb2)) (isRestricted_unitRadius_add hRc1 hRc2)).trans
    (max_le ((unitRadius_gaussNorm_sub_le_max hRa (isRestricted_unitRadius_add hRb1 hRb2)).trans (max_le ?_ ?_)) ?_)
  ·
    refine (hddP _ _).trans ?_
    have : y * z - j (x1 * x2) = y * (z - j x2) + (y - j x1) * j x2 := by rw [map_mul]; ring
    rw [this]
    have hn := IsUltrametricDist.norm_add_le_max (y * (z - j x2)) ((y - j x1) * j x2)
    rw [norm_mul, norm_mul, hj] at hn
    rcases le_total (‖y‖ * ‖z - j x2‖) (‖y - j x1‖ * ‖x2‖) with hle | hle
    · rw [max_eq_right hle] at hn
      refine (mul_le_mul_of_nonneg_left hn hε0).trans ?_
      refine (norms_le_uniformBound _ _ (norm_nonneg _) hx1.le (norm_nonneg _) ?_).1
      nlinarith
    · rw [max_eq_left hle] at hn
      refine (mul_le_mul_of_nonneg_left hn hε0).trans ?_
      rw [mul_comm ‖y‖]
      refine (norms_le_uniformBound _ _ (norm_nonneg _) hx2.le hy0 ?_).1
      nlinarith
  · refine (unitRadius_gaussNorm_add_le_max hRb1 hRb2).trans (max_le ?_ ?_)
    · rw [G_mulC _ (isRestricted_unitRadius_sub (hddR y) (hR x1))]
      refine (mul_le_mul_of_nonneg_right (hddP _ _) hz0).trans ?_
      rw [mul_assoc]
      exact (norms_le_uniformBound _ _ (norm_nonneg _) hx1.le hz0 (by nlinarith)).1
    · rw [G_mulC _ (hR x1)]
      refine (mul_le_mul_of_nonneg_right (hG _) (norm_nonneg _)).trans ?_
      rw [mul_assoc, mul_comm ‖x1‖]
      exact (norms_le_uniformBound _ _ (norm_nonneg _) hx2.le (norm_nonneg _) (by nlinarith [norm_nonneg x1])).1
  · refine (unitRadius_gaussNorm_add_le_max hRc1 hRc2).trans (max_le ?_ ?_)
    · rw [gaussNorm_one_C_mul _ (hddR z)]
      refine (mul_le_mul_of_nonneg_left (hddG z) (norm_nonneg _)).trans ?_
      exact (norms_le_uniformBound _ _ (norm_nonneg _) hx1.le hz0 (by nlinarith)).2
    · rw [gaussNorm_one_C_mul _ (isRestricted_unitRadius_sub (hddR z) (hR x2)), hj]
      refine (mul_le_mul_of_nonneg_left (hddP _ _) (norm_nonneg _)).trans ?_
      calc ‖x1‖ * (ε0 * ‖z - j x2‖) = ‖z - j x2‖ * (ε0 * ‖x1‖) := by ring
        _ ≤ δ := (norms_le_uniformBound _ _ (norm_nonneg _) hx2.le (norm_nonneg _) (by nlinarith [norm_nonneg x1])).2

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
