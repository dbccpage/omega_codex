import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.TestIntegral.DiagonalUnitaryInverse

open Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterTestIntegral
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SymmetricFunctions
variable {𝕜 : Type} [RCLike 𝕜] {N r : ℕ}

theorem bounds_of_abs_inv_sub_one_le {T k : ℝ} (hT : 0 < T) (hk : k ≤ 1 / 2) (h : |T⁻¹ - 1| ≤ k) : |T - 1| ≤ 2 * k ∧ T ≤ 2 ∧ 2 / 3 ≤ T := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have h3 : T * T⁻¹ = 1 := mul_inv_cancel₀ hT.ne'
  have h4 : T ≤ 2 := by nlinarith
  have h5 : 2 / 3 ≤ T := by nlinarith
  refine ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, h4, h5⟩

theorem lowerBlockMatrix_top_left (x : GL (Fin r) 𝕜) (Y : Fin r → Fin (N + 1 - r - 1) → 𝕜) (c d : Fin r) (h1 : r - 1 - d.val < N)
    (h2 : r - 1 - c.val < N) : lowerBlockMatrix x Y ⟨r - 1 - d.val, h1⟩ ⟨r - 1 - c.val, h2⟩ = x.inv c d := by
  have hc := c.isLt
  have hd := d.isLt
  have h3 : r - 1 - d.val < r := by omega
  have h4 : r - 1 - c.val < r := by omega
  simp only [lowerBlockMatrix, dif_pos h3, dif_pos h4]
  exact congrArg₂ (fun a b => x.inv a b) (Fin.ext (by show r - 1 - (r - 1 - c.val) = c.val; omega))
    (Fin.ext (by show r - 1 - (r - 1 - d.val) = d.val; omega))

theorem lowerBlockMatrix_bottom_left (x : GL (Fin r) 𝕜) (Y : Fin r → Fin (N + 1 - r - 1) → 𝕜) (m : Fin (N + 1 - r - 1)) (a : Fin r)
    (h1 : N - 1 - m.val < N) (h2 : r - 1 - a.val < N) :
    lowerBlockMatrix x Y ⟨N - 1 - m.val, h1⟩ ⟨r - 1 - a.val, h2⟩ = -∑ c, Y c m * x.inv a c := by
  have hc := m.isLt
  have hd := a.isLt
  have h3 : ¬ N - 1 - m.val < r := by omega
  have h4 : r - 1 - a.val < r := by omega
  simp only [lowerBlockMatrix, dif_neg h3, dif_pos h4]
  have e1 : (⟨N - 1 - (N - 1 - m.val), by omega⟩ : Fin (N + 1 - r - 1)) = m := Fin.ext (by show N - 1 - (N - 1 - m.val) = m.val; omega)
  have e2 : (⟨r - 1 - (r - 1 - a.val), by omega⟩ : Fin r) = a := Fin.ext (by show r - 1 - (r - 1 - a.val) = a.val; omega)
  rw [e1, e2]

theorem supp (h : r ≤ N) (η : ℝ) (hη : 0 < η) : ∃ ε : ℝ, 0 < ε ∧ ∀ (t : Fin r → 𝕜ˣ) (o : GL (Fin r) 𝕜)
    (Y : Fin r → Fin (N + 1 - r - 1) → 𝕜) (u σ : GL (Fin N) 𝕜), IsUnitaryGL o → Uni u → (∀ i j, ‖(σ.val - 1) i j‖ ≤ ε) →
    lw (dg t * o) Y = u * σ →
    (∀ a b, ‖(u.val - 1) a b‖ ≤ η) ∧ (∀ a b, ‖((dg t * o).inv - 1) a b‖ ≤ η) ∧
    (∀ a b, ‖((dg t * o).val - 1) a b‖ ≤ η) ∧
    (∀ i, 1 / 2 ≤ ‖(t i).val‖ ∧ ‖(t i).val‖ ≤ 2) ∧ ∀ c m, ‖Y c m‖ ≤ 1 := by
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨η₁, hη₁, h1η, h11⟩ : ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ η ∧ η₁ ≤ 1 :=
    ⟨min η 1, lt_min hη one_pos, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = η₁ / (8 + 2 * r) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  have hk : (8 + 2 * r) * e = η₁ := by rw [he]; field_simp
  have hre : 0 ≤ r * e := by positivity
  obtain ⟨ε, hε, H⟩ := near (𝕜 := 𝕜) N e he0
  refine ⟨ε, hε, fun t o Y u σ ho hu hσ hl => ?_⟩
  have xo := x_orth ho t
  have xq := x_q ho t
  have xv := diagonal_mul_unitary_eq_norm_sq_mul_star_inv ho t
  obtain ⟨x, hx⟩ : ∃ x, x = dg t * o := ⟨_, rfl⟩
  rw [← hx] at hl xo xq xv ⊢
  have hg : (of (lowerBlockMatrix x Y) : Matrix (Fin N) (Fin N) 𝕜) = u.val * σ.val := by
    rw [← Units.val_mul, ← hl, lw_eq_lowerBlockUnit h]; rfl
  obtain ⟨n1, n2⟩ := H (fun i => i.val < r) (fun a b hab hb => lt_of_le_of_lt hab hb) u.val u⁻¹.val
    (of (lowerBlockMatrix x Y)) σ.val hu (uni_inv hu) (by simp)
    (by
      intro a b hb
      simp only [of_apply, lowerBlockMatrix, dif_neg hb]
      by_cases ha : a.val < r
      · have : a ≠ b := fun h => hb (h ▸ ha)
        simp [ha, this]
      · simp [ha])
    (by
      intro a b ha hb hab
      obtain ⟨f, hf⟩ : ∃ f : Fin r → 𝕜, f = fun c => x.inv c ⟨r - 1 - a.val, by omega⟩ *
        star (x.inv c ⟨r - 1 - b.val, by omega⟩) := ⟨_, rfl⟩
      have h1 : ∀ l : Fin N, (of (lowerBlockMatrix x Y) : Matrix (Fin N) (Fin N) 𝕜) a l * star ((of (lowerBlockMatrix x Y) : Matrix (Fin N) (Fin N) 𝕜) b l)
          = if hl : l.val < r then f ⟨r - 1 - l.val, by omega⟩ else 0 := by
        intro l
        by_cases hl : l.val < r
        · simp only [hf, of_apply, lowerBlockMatrix, dif_pos ha, dif_pos hb, dif_pos hl]
        · simp only [of_apply, lowerBlockMatrix, dif_pos ha, dif_neg hl, zero_mul]
      rw [Finset.sum_congr rfl fun l _ => h1 l, sum_rev h f, hf]
      refine xo _ _ fun h2 => hab (Fin.ext ?_)
      have := congrArg Fin.val h2
      simp only at this
      omega)
    hg hσ
  have hB : ∀ c d, ‖(x.inv - 1) c d‖ ≤ e := by
    intro c d
    have hc := c.isLt
    have hd := d.isLt
    have := n2 ⟨r - 1 - d.val, by omega⟩ ⟨r - 1 - c.val, by omega⟩
    rw [Matrix.sub_apply, of_apply, lowerBlockMatrix_top_left, Matrix.one_apply] at this
    rw [Matrix.sub_apply, Matrix.one_apply]
    rwa [if_congr (show ((⟨r - 1 - d.val, by omega⟩ : Fin N) = ⟨r - 1 - c.val, by omega⟩) ↔ c = d by
      simp only [Fin.ext_iff]; omega) rfl rfl] at this
  have hT : ∀ i, |‖(t i).val‖ ^ 2 - 1| ≤ 2 * ((3 + r) * e) ∧ ‖(t i).val‖ ^ 2 ≤ 2 ∧ 2 / 3 ≤ ‖(t i).val‖ ^ 2 := by
    intro i
    have h1 := abs_sum_norm_sq_sub_one_le x.inv e he0.le (by nlinarith) hB i
    rw [xq] at h1
    exact bounds_of_abs_inv_sub_one_le (by have := norm_pos_iff.2 (t i).ne_zero; positivity) (by nlinarith) h1
  have hV : ∀ a b, ‖(x.val - 1) a b‖ ≤ η₁ := by
    intro b a
    obtain ⟨t1, t2, t3⟩ := hT b
    obtain ⟨T, hTT⟩ : ∃ T : ℝ, T = ‖(t b).val‖ ^ 2 := ⟨_, rfl⟩
    rw [← hTT] at t1 t2 t3
    have hb := hB a b
    rw [Matrix.sub_apply, Matrix.one_apply] at hb
    rw [Matrix.sub_apply, Matrix.one_apply, xv, ← hTT]
    have nT : ‖(T : 𝕜)‖ ≤ 2 := by rw [RCLike.norm_ofReal, abs_of_nonneg (by linarith)]; exact t2
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl] at hb ⊢
      have : (T : 𝕜) * star (x.inv a a) - 1 = (T : 𝕜) * star (x.inv a a - 1) + ((T - 1 : ℝ) : 𝕜) := by
        rw [star_sub, star_one]; push_cast; ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_star, RCLike.norm_ofReal (K := 𝕜) (T - 1)]
      have := mul_le_mul nT hb (norm_nonneg _) (by norm_num)
      nlinarith
    · rw [if_neg hab, sub_zero] at hb
      rw [if_neg (Ne.symm hab), sub_zero, norm_mul, norm_star]
      have := mul_le_mul nT hb (norm_nonneg _) (by norm_num)
      nlinarith
  refine ⟨fun a b => (n1 a b).trans (by nlinarith), fun a b => (hB a b).trans (by nlinarith),
    fun a b => (hV a b).trans h1η, fun i => ?_, fun c m => ?_⟩
  · obtain ⟨_, t2, t3⟩ := hT i
    have := norm_nonneg (t i).val
    constructor
    · by_contra h9; push Not at h9; nlinarith
    · by_contra h9; push Not at h9; nlinarith
  · have hm := m.isLt
    have hz : ∀ a : Fin r, ‖-∑ c, Y c m * x.inv a c‖ ≤ e := by
      intro a
      have ha := a.isLt
      have := n2 ⟨N - 1 - m.val, by omega⟩ ⟨r - 1 - a.val, by omega⟩
      rw [Matrix.sub_apply, of_apply, lowerBlockMatrix_bottom_left, Matrix.one_apply, if_neg (by simp only [Fin.ext_iff]; omega), sub_zero] at this
      exact this
    have hY : Y c m = -∑ a, x.val c a * (-∑ c', Y c' m * x.inv a c') := by
      have h2 : ∀ a : Fin r, x.val c a * (-∑ c', Y c' m * x.inv a c') = -∑ c', Y c' m * (x.val c a * x.inv a c') := by
        intro a; rw [mul_neg, Finset.mul_sum]; congr 1
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [Finset.sum_congr rfl fun a _ => h2 a, Finset.sum_neg_distrib, Finset.sum_comm]
      simp only [← Finset.mul_sum, vi]
      simp
    rw [hY, norm_neg]
    refine (norm_sum_le _ _).trans ((sum_le_card (c := 2 * e) fun a => ?_).trans (by nlinarith))
    rw [norm_mul]
    have h3 : ‖x.val c a‖ ≤ 2 := by
      have := hV c a
      rw [Matrix.sub_apply] at this
      have h4 : ‖(1 : Matrix (Fin r) (Fin r) 𝕜) c a‖ ≤ 1 := by
        rw [Matrix.one_apply]; split_ifs <;> simp
      calc ‖x.val c a‖ = ‖(x.val c a - (1 : Matrix (Fin r) (Fin r) 𝕜) c a) + (1 : Matrix (Fin r) (Fin r) 𝕜) c a‖ := by simp
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    exact mul_le_mul h3 (hz a) (norm_nonneg _) (by norm_num)

end GeneralLinearForms.Proofs₂.ParameterTestIntegral
