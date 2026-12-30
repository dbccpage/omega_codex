import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SupportCutting.LevelOfMean

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SupportCuttingStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LocalZetaFunction GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem case2b (hB : AdeleComponentProperties k) (h0 : LastRowUnipotentIdentity) {χ : v.adicCompletion k → ℂ} {ρ : ℝ} (hχ : Chr χ ρ) (j : ℕ) (hj0 : 0 < j) (hj : j < n + 1) (t τ : v.adicCompletion k) (A r : ℝ)
    (T : Finset (Fin (n + 1) → v.adicCompletion k)) (g : GL (Fin (n + 1)) (v.adicCompletion k)) (F : GL (Fin (n + 1)) (v.adicCompletion k) → ℂ) (c : ℂ)
    (hz0 : ∀ i : Fin (n + 1), i.val < j → lr g i = 0) (hne : lr g ⟨j, hj⟩ ≠ 0) (hbd : ∀ b : Fin (n + 1), j ≤ b.val → ‖τ‖ * ‖lr g b‖ ≤ A * ‖lr g ⟨j, hj⟩‖)
    (hτ : χ τ ≠ 1) (hA : 0 ≤ A) (hr1 : r ≤ 1) (hrt : r ≤ ‖t‖) (hrρ : r ≤ ρ)
    (hTs : ∀ f : (Fin (n + 1) → v.adicCompletion k) → ℂ, (∀ z l, (∀ b, ‖l b‖ ≤ r) → f (z + l) = f z) → ∀ d, (∀ b, ‖d b‖ ≤ A) → ∑ z ∈ T, f (d + z) = ∑ z ∈ T, f z)
    (hU : IsUnipotentRadicalInvariant F) (hL : HasLevelAlong v (MonoidHom.id _) t F) : ∑ z ∈ T, c * χ (- z ⟨j, hj⟩) * F (g * Y j z) = 0 := by
  have hinv : ∀ z l : Fin (n + 1) → v.adicCompletion k, (∀ b, ‖l b‖ ≤ r) → c * χ (- (z + l) ⟨j, hj⟩) * F (g * Y j (z + l)) = c * χ (- z ⟨j, hj⟩) * F (g * Y j z) := by
    intro z l hl
    have hr0 : 0 ≤ r := (norm_nonneg _).trans (hl 0)
    have e1 : χ (- (z + l) ⟨j, hj⟩) = χ (- z ⟨j, hj⟩) := by
      rw [Pi.add_apply, neg_add, hχ.add, hχ.one (- l ⟨j, hj⟩) (by rw [norm_neg]; exact (hl _).trans hrρ), mul_one]
    have e2 : F (g * Y j (z + l)) = F (g * Y j z) := by
      rw [Y_add, ← mul_assoc]
      exact hL _ (un_mem_Kl_of_norm_le hB t _ (Nz_mul j l l) r hr1 hrt (Nz_bd j l r hr0 hl)) _
    rw [e1, e2]
  let d : Fin (n + 1) → v.adicCompletion k := fun b => if j ≤ b.val then τ * lr g b / lr g ⟨j, hj⟩ else 0
  have hd : ∀ b, ‖d b‖ ≤ A := by
    intro b
    by_cases hb : j ≤ b.val
    · simp only [d, if_pos hb]
      rw [norm_div, norm_mul, div_le_iff₀ (norm_pos_iff.2 hne)]
      exact hbd b hb
    · simpa [d, hb] using hA
  obtain ⟨x, hx⟩ := h0 (v.adicCompletion k) n j g (Y j d) τ hj hj0 hz0 hne (by
    intro a b
    rw [Y_val]
    congr 1
    by_cases hb : a.val + 1 = j ∧ j ≤ b.val
    · rw [if_pos hb, if_pos hb]; simp only [d, if_pos hb.2]; rfl
    · rw [if_neg hb, if_neg hb])
  have key := hTs (fun z => c * χ (- z ⟨j, hj⟩) * F (g * Y j z)) hinv d hd
  have htr : ∀ z, c * χ (- (d + z) ⟨j, hj⟩) * F (g * Y j (d + z)) = χ (-τ) * (c * χ (- z ⟨j, hj⟩) * F (g * Y j z)) := by
    intro z
    have e0 : d ⟨j, hj⟩ = τ := by simp only [d]; rw [if_pos le_rfl]; field_simp
    have e1 : χ (- (d + z) ⟨j, hj⟩) = χ (-τ) * χ (- z ⟨j, hj⟩) := by rw [Pi.add_apply, neg_add, hχ.add, e0]
    have e2 : F (g * Y j (d + z)) = F (g * Y j z) := by rw [Y_add, ← mul_assoc, hx, mul_assoc, hU]
    rw [e1, e2]; ring
  simp only [htr, ← Finset.mul_sum] at key
  have hne1 : χ (-τ) ≠ 1 := by
    intro e
    have := chr_neg hχ τ
    rw [e, one_mul] at this
    exact hτ this
  have : (χ (-τ) - 1) * ∑ z ∈ T, c * χ (- z ⟨j, hj⟩) * F (g * Y j z) = 0 := by rw [sub_mul, key]; ring
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne1)

theorem van (hB : AdeleComponentProperties k) (h0 : LastRowUnipotentIdentity) {χ : v.adicCompletion k → ℂ} {ρ : ℝ} (hχ : Chr χ ρ) (j : ℕ) (hj0 : 0 < j) (hj : j < n + 1) (t τ : v.adicCompletion k) (A r ε₁ ε' : ℝ)
    (T : Finset (Fin (n + 1) → v.adicCompletion k)) (F : GL (Fin (n + 1)) (v.adicCompletion k) → ℂ)
    (hτ : χ τ ≠ 1) (hτA : ‖τ‖ ≤ A * ε₁) (hA : 1 ≤ A) (hr1 : r ≤ 1) (hrt : r ≤ ‖t‖) (hrρ : r ≤ ρ) (hε₁ : ε₁ ≤ 1 / 2) (hε' : 0 < ε') (hεA : ε' * A ≤ ε₁)
    (hεr : A * (ε' / ε₁) * A ≤ r) (hT : ∀ z ∈ T, ∀ b, ‖z b‖ ≤ A)
    (hTs : ∀ f : (Fin (n + 1) → v.adicCompletion k) → ℂ, (∀ z l, (∀ b, ‖l b‖ ≤ r) → f (z + l) = f z) → ∀ d, (∀ b, ‖d b‖ ≤ A) → ∑ z ∈ T, f (d + z) = ∑ z ∈ T, f z)
    (hU : IsUnipotentRadicalInvariant F) (hL : HasLevelAlong v (MonoidHom.id _) t F) (hV : Van (j + 1) ε₁ F) : Van j ε' (act (mm j hj χ T) F) := by
  rintro g ⟨l₀, hl₀, hs⟩
  have hε0 : 0 < ε₁ := lt_of_lt_of_le (by positivity) hεA
  unfold act
  rw [mm_sum_mul_eq_average j hj χ T (fun y => F (g * y))]
  obtain ⟨l, hl, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun b : Fin (n + 1) => j ≤ b.val) (fun b => ‖lr g b‖) ⟨l₀, by simp [hl₀]⟩
  have hl' : j ≤ l.val := by simpa using hl
  have hmax' : ∀ b : Fin (n + 1), j ≤ b.val → ‖lr g b‖ ≤ ‖lr g l‖ := fun b hb => hmax b (by simp [hb])
  have hsm : ∀ i : Fin (n + 1), i.val < j → ‖lr g i‖ ≤ ε' * ‖lr g l‖ := fun i hi => (hs i hi).trans (mul_le_mul_of_nonneg_left (hmax' l₀ hl₀) hε'.le)
  have hpos : 0 < ‖lr g l‖ := by
    obtain ⟨b, hb⟩ := row_ne g
    have hb' := norm_pos_iff.2 hb
    by_cases hbj : b.val < j
    · have h1 := hsm b hbj
      by_contra hcon
      have h2 : ‖lr g l‖ = 0 := le_antisymm (not_lt.1 hcon) (norm_nonneg _)
      rw [h2, mul_zero] at h1
      linarith
    · exact lt_of_lt_of_le hb' (hmax' b (by omega))
  by_cases hc : ‖lr g ⟨j, hj⟩‖ ≤ ε₁ * ‖lr g l‖
  · refine Finset.sum_eq_zero fun z hz => ?_
    rw [hV _ (case1 j hj0 hj ε₁ A ε' g z l hl' hpos hsm hc hε₁ hε' hA hεA (hT z hz)), mul_zero]
  · push Not at hc
    have hne : lr g ⟨j, hj⟩ ≠ 0 := by
      intro e; rw [e, norm_zero] at hc
      have : 0 < ε₁ * ‖lr g l‖ := by positivity
      linarith
    let w : Fin (n + 1) → v.adicCompletion k := fun b => if b.val < j then - lr g b / lr g ⟨j, hj⟩ else 0
    have hδ : 0 ≤ ε' / ε₁ := by positivity
    have hw : ∀ b, ‖w b‖ ≤ ε' / ε₁ := by
      intro b
      by_cases hb : b.val < j
      · simp only [w, if_pos hb]
        rw [norm_div, norm_neg, div_le_div_iff₀ (norm_pos_iff.2 hne) hε0]
        calc ‖lr g b‖ * ε₁ ≤ (ε' * ‖lr g l‖) * ε₁ := mul_le_mul_of_nonneg_right (hsm b hb) hε0.le
          _ = ε' * (ε₁ * ‖lr g l‖) := by ring
          _ ≤ ε' * ‖lr g ⟨j, hj⟩‖ := mul_le_mul_of_nonneg_left hc.le hε'.le
      · simpa [w, hb] using hδ
    have hrow : ∀ b : Fin (n + 1), lr (g * Lo j w) b = if b.val < j then 0 else lr g b := by
      intro b
      rw [lrLo j hj]
      by_cases hb : b.val < j
      · simp only [w, if_pos hb]; field_simp; ring
      · simp [hb]
    have e : ∑ z ∈ T, (T.card : ℂ)⁻¹ * χ (- z ⟨j, hj⟩) * F (g * Y j z) = ∑ z ∈ T, (T.card : ℂ)⁻¹ * χ (- z ⟨j, hj⟩) * F (g * Lo j w * Y j z) :=
      Finset.sum_congr rfl fun z hz => by
        rw [case2a hB j hj t A (ε' / ε₁) g z w hA hδ (hT z hz) hw (hεr.trans hr1) (hεr.trans hrt) F hL]
    rw [e]
    have hjj : lr (g * Lo j w) ⟨j, hj⟩ = lr g ⟨j, hj⟩ := by rw [hrow]; simp
    refine case2b hB h0 hχ j hj0 hj t τ A r T _ F _ (fun i hi => by rw [hrow, if_pos hi]) (by rw [hjj]; exact hne) ?_ hτ (by linarith) hr1 hrt hrρ hTs hU hL
    intro b hb
    rw [hjj, hrow, if_neg (by omega)]
    calc ‖τ‖ * ‖lr g b‖ ≤ (A * ε₁) * ‖lr g l‖ := mul_le_mul hτA (hmax' b hb) (norm_nonneg _) (by positivity)
      _ = A * (ε₁ * ‖lr g l‖) := by ring
      _ ≤ A * ‖lr g ⟨j, hj⟩‖ := mul_le_mul_of_nonneg_left hc.le (by linarith)

end GeneralLinearForms.Proofs₂.SupportCuttingStep
