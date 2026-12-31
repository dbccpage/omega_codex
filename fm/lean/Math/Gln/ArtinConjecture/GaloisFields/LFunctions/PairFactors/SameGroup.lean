import Gln.ArtinConjecture.GaloisFields.LFunctions.PairFactors.ShiftedNumerators
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.FactorSameGroup
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

set_option maxHeartbeats 800000 in
theorem fSame_core : ArtinGalois.FactorConvergenceClaims.CommonShiftFactors := by
  intro hT hCh hL c
  obtain ⟨-, -, -, -, -, hNu, -⟩ := hT.1
  obtain ⟨C₀, hC₀⟩ := hL c
  let A : ℝ := (3 * c.C₁ * (c.C + 1) + 1) + (3 + c.C + 2 * c.C₁ * c.C) + |C₀| + c.C₁ + 1
  refine ⟨10 * A, fun B W hW => ?_⟩
  obtain ⟨hC1, hC⟩ : 1 ≤ c.C₁ ∧ 1 ≤ c.C := ⟨hW.A1.2.1, hW.A1.2.2.1⟩
  have hA0 : 0 ≤ A := by positivity
  have a1 : 3 * c.C₁ * (c.C + 1) + 1 ≤ A := by
    have : 0 ≤ c.C₁ * c.C := by positivity
    have := abs_nonneg C₀
    simp only [A]; linarith
  have a2 : 3 + c.C + 2 * c.C₁ * c.C ≤ A := by
    have : 0 ≤ c.C₁ * c.C := by positivity
    have := abs_nonneg C₀
    simp only [A]; linarith
  have a3 : 1 + |C₀| ≤ A := by
    have : 0 ≤ c.C₁ * c.C := by positivity
    simp only [A]; linarith
  have a4 : c.C₁ ≤ A := by
    have : 0 ≤ c.C₁ * c.C := by positivity
    have := abs_nonneg C₀
    simp only [A]; linarith
  obtain ⟨hrho, hls⟩ := hC₀ B W hW
  obtain ⟨K₁, T₁, hK₁, h₁⟩ := hrho
  obtain ⟨K₂, T₂, hK₂, h₂⟩ := hls 1 one_pos
  obtain ⟨_, T₃, -, h₃⟩ := hCh B c W hW
  obtain ⟨T₄, h₄⟩ := big_ev hW
  obtain ⟨K₅, hK₅, h₅⟩ := norm_DL_le_mul_pow_in_strip hW
  obtain ⟨K₆, T₆, hK₆, h₆⟩ := norm_omega_le_mul_rpow_neg_rank hW
  obtain ⟨T₇, h₇⟩ := cst_bd hW
  let Q : ℝ := 1 + K₁ + K₂ + K₅ + 8 * K₆
  have q1 : 1 ≤ Q := by simp only [Q]; linarith
  refine ⟨Q ^ 10, T₁ ⊔ T₂ ⊔ T₃ ⊔ T₄ ⊔ T₆ ⊔ T₇, by positivity, fun i hi M hM ξ hξ => ?_⟩
  simp only [sup_le_iff] at hi
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t6⟩, t7⟩ := hi
  have hB := h₄ i t4
  have hT1 := hB.T1
  have hT0 : 0 < W.T i := by linarith
  obtain ⟨-, hχd, hχb, -⟩ := hNu B c W hW i
  let P : ℝ := Q * W.T i ^ A
  have hP1 : 1 ≤ P := one_le_mul_of_one_le_of_one_le q1 (Real.one_le_rpow hT1 hA0)
  have hP0 : 0 < P := by linarith
  have up : ∀ k a : ℝ, 0 ≤ k → k ≤ Q → a ≤ A → k * W.T i ^ a ≤ P := fun k a hk hkQ ha =>
    mul_le_mul hkQ (Real.rpow_le_rpow_of_exponent_le hT1 ha) (by positivity) (by linarith)
  have hP10 : ∀ n : ℕ, n ≤ 10 → P ^ n ≤ Q ^ 10 * W.T i ^ (10 * A) := fun n hn => by
    refine (pow_le_pow_right₀ hP1 hn).trans (le_of_eq ?_)
    simp only [P]
    rw [mul_pow, mul_comm (10 : ℝ) A, ← Real.rpow_natCast (W.T i ^ A) 10, ← Real.rpow_mul hT0.le]
    norm_num
  have hX0 : 0 < W.X i := by linarith [hB.X1]
  have hDLb : ∀ π π', W.Pool c i π → W.Pool c i π' → ∀ z : ℂ, -c.ϑ ≤ z.re → W.ι i ≤ |z.re| → |z.re| ≤ 1 →
      |z.im| ≤ 40 * W.H c i → ‖W.DL π π' z‖ ≤ P := fun π π' p p' z a b d e =>
    (h₅ i hB π π' p p' z a b d e).trans (up _ _ hK₅ (by simp only [Q]; linarith) a1)
  have hm := members_bounds_of_onC hW hB hξ
  have := hB.ιpos; have := hB.ιy; have := hB.th; have := hB.y20; have := hB.l5; have := hB.H1
  refine ⟨wt_diff hW hχd hB hξ, fun w w0 wy him => ?_, fun ξ₁ hξ₁ => ⟨?_, fun w w0 wy wim => ?_⟩⟩
  · obtain ⟨κ, s⟩ := ξ
    simp only [mems_add_eq_map, List.forall_mem_map] at him
    have hf : ∀ a ∈ kindPointMembers (κ, s), ∀ E : ℝ, 0 ≤ E → (‖W.χ c i (a.2 + w)‖ ≤ 8 * W.H c i * E) →
        ‖W.ω i a.1 (a.2 + w) * W.χ c i (a.2 + w)‖ ≤ P ^ 2 * W.X i ^ (-(B.rank a.1 : ℝ) * w.re) * E := by
      intro a ha E hE hχ
      obtain ⟨hp, r1, r2, -⟩ := hm a ha
      have := h₆ i t6 hB a.1 hp (a.2 + w) w.re (by simp; linarith) (by simp; linarith) (him a ha) w0
        (by simp; linarith)
      rw [norm_mul]
      have hH : W.H c i ≤ W.T i ^ A := Real.rpow_le_rpow_of_exponent_le hT1 a4
      calc _ ≤ K₆ * W.T i ^ (3 + c.C + 2 * c.C₁ * c.C) * W.X i ^ (-(B.rank a.1 : ℝ) * w.re) * (8 * W.H c i * E) :=
            mul_le_mul this hχ (norm_nonneg _) (by positivity)
        _ = (8 * K₆ * W.T i ^ (3 + c.C + 2 * c.C₁ * c.C)) * W.H c i * W.X i ^ (-(B.rank a.1 : ℝ) * w.re) * E := by ring
        _ ≤ P * P * W.X i ^ (-(B.rank a.1 : ℝ) * w.re) * E := by
            gcongr
            · exact up _ _ (by linarith) (by simp only [Q]; linarith) a2
            · refine le_trans ?_ (up 1 A zero_le_one q1 le_rfl)
              linarith
        _ = _ := by ring
    have hchi : ∀ a ∈ kindPointMembers (κ, s), ‖W.χ c i (a.2 + w)‖ ≤ 8 * W.H c i * 1 ∧ (5 / 2 * W.H c i ≤ |(a.2 + w).im| →
        ‖W.χ c i (a.2 + w)‖ ≤ 8 * W.H c i * Real.exp (-(W.H c i) ^ 2 / 4)) := by
      intro a ha
      obtain ⟨-, r1, r2, -⟩ := hm a ha
      obtain ⟨x1, -, x3⟩ := hχb (a.2 + w) (by rw [abs_le]; simp; constructor <;> linarith)
      exact ⟨by linarith, x3⟩
    have hXle : ∀ n : ℕ, W.X i ^ (-(n : ℝ) * w.re) ≤ 1 := fun n =>
      Real.rpow_le_one_of_one_le_of_nonpos hB.X1 (by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ _)])
    rcases κ with π | ⟨π, π', z⟩
    · have hi1 : (π, s) ∈ kindPointMembers (Sum.inl π, s) := by simp [kindPointMembers]
      simp only [wt, kindRank]
      refine ⟨?_, ?_⟩
      · refine (hf _ hi1 1 zero_le_one (hchi _ hi1).1).trans ?_
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right (hP10 2 (by norm_num)) (by positivity)
      · rintro ⟨a, ha, norms_le_uniformBound⟩
        simp only [kindPointMembers, List.mem_singleton] at ha
        subst ha
        refine (hf _ hi1 _ (Real.exp_pos _).le ((hchi _ hi1).2 norms_le_uniformBound)).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact (mul_le_of_le_one_right (by positivity) (hXle _)).trans (hP10 2 (by norm_num))
    · obtain ⟨hc, hπM⟩ := hξ.1
      have hc' := ((h₃ i t3).2 π π' π' z z hc hc).2.2
      have hzr := couple_re hW hc
      have h5 := hc.2.2.2.2.1
      have hi1 : (π, s) ∈ kindPointMembers (Sum.inr (π, π', z), s) := by simp [kindPointMembers]
      have hi2 : (π', s - z) ∈ kindPointMembers (Sum.inr (π, π', z), s) := by simp [kindPointMembers]
      obtain ⟨hp, r1, r2, -⟩ := hm _ hi1
      obtain ⟨hp', -, -, -⟩ := hm _ hi2
      have i1 : |s.im + w.im| ≤ 3 * W.H c i := by simpa using him _ hi1
      have i2 : |s.im - z.im + w.im| ≤ 3 * W.H c i := by simpa using him _ hi2
      rw [abs_le] at i1 i2
      have g1 : ‖W.DL (B.star π) π' (-(s + w) - (s + w - z))‖ ≤ P := by
        have e : (-(s + w) - (s + w - z)).re = -2 * s.re - 2 * w.re + z.re := by simp; ring
        refine hDLb _ _ (pool_star hW hp) hp' _ (by rw [e]; linarith) ?_ ?_ ?_
        · rw [e, abs_of_neg (by linarith)]; linarith
        · rw [e, abs_of_neg (by linarith)]; linarith
        · simp; rw [abs_le]; constructor <;> linarith
      have g2 : ‖W.DL π (B.star π') (s + w + (s + w - z))‖ ≤ P := by
        have e : (s + w + (s + w - z)).re = 2 * s.re + 2 * w.re - z.re := by simp; ring
        refine hDLb _ _ hp (pool_star hW hp') _ (by rw [e]; linarith) ?_ ?_ ?_
        · rw [e, abs_of_pos (by linarith)]; linarith
        · rw [e, abs_of_pos (by linarith)]; linarith
        · simp; rw [abs_le]; constructor <;> linarith
      obtain ⟨d1, d2⟩ := h₇ i t7 hB π π' z hc hc'
      have g4 : ‖(deriv (W.DD π π') z)⁻¹‖ ≤ P := by
        rw [norm_inv]
        refine (inv_anti₀ (by positivity) d1).trans ?_
        rw [one_div, inv_inv]
        simpa using up 1 1 zero_le_one q1 (by linarith [abs_nonneg C₀])
      have g3 : ‖(W.DL π' π (-z))⁻¹‖ ≤ P := by
        have hr := (h₁ i t1 M hM).1 (.inr (π, π', z)) hξ.1
        simp only [rho] at hr
        have l1 : W.T i ^ (-|C₀|) / (1 + K₁) ≤ min 1 (2 * -z.re) := by
          have l2 : W.T i ^ (-|C₀|) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT1 (by linarith [abs_nonneg C₀])
          have l3 : W.T i ^ (-|C₀|) ≤ W.T i ^ (-C₀) :=
            Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [le_abs_self C₀])
          rw [div_le_iff₀ (by linarith)]
          rcases min_choice (1:ℝ) (2 * -z.re) with h | h <;> rw [h] <;> nlinarith
        rw [norm_inv]
        refine (inv_anti₀ (by positivity) (le_trans (mul_le_mul_of_nonneg_left l1 (by positivity)) d2)).trans ?_
        refine le_trans (le_of_eq ?_) (up (1 + K₁) (1 + |C₀|) (by linarith) (by simp only [Q]; linarith) a3)
        rw [Real.rpow_neg hT0.le, Real.rpow_add hT0, Real.rpow_one]
        field_simp
      have hwt : ∀ E₁ E₂ : ℝ, 0 ≤ E₁ → 0 ≤ E₂ → ‖W.χ c i (s + w)‖ ≤ 8 * W.H c i * E₁ →
          ‖W.χ c i (s - z + w)‖ ≤ 8 * W.H c i * E₂ →
          ‖wt W c i (Sum.inr (π, π', z), s + w)‖ ≤
            Q ^ 10 * W.T i ^ (10 * A) * W.X i ^ (-((B.rank π + B.rank π' : ℕ) : ℝ) * w.re) * (E₁ * E₂) := by
        intro E₁ E₂ e1 e2 c1 c2
        have f1 := hf _ hi1 E₁ e1 c1
        have f2 := hf _ hi2 E₂ e2 c2
        simp only [sub_add_eq_add_sub] at f2
        simp only [wt, norm_mul] at f1 f2 ⊢
        calc _ ≤ P ^ 2 * W.X i ^ (-(B.rank π : ℝ) * w.re) * E₁ * (P ^ 2 * W.X i ^ (-(B.rank π' : ℝ) * w.re) * E₂) *
              P * P * P * P := by gcongr
          _ = P ^ 8 * W.X i ^ (-((B.rank π + B.rank π' : ℕ) : ℝ) * w.re) * (E₁ * E₂) := by
              rw [Nat.cast_add, neg_add, add_mul, Real.rpow_add hX0]; ring
          _ ≤ _ := by gcongr; exact hP10 8 (by norm_num)
      refine ⟨?_, ?_⟩
      · exact (hwt 1 1 zero_le_one zero_le_one (hchi _ hi1).1 (hchi _ hi2).1).trans (le_of_eq (by simp [kindRank]))
      · rintro ⟨a, ha, norms_le_uniformBound⟩
        simp only [mems_add_eq_map, List.mem_map] at ha
        obtain ⟨a, ha, rfl⟩ := ha
        have hab : ∀ u, u ≤ Q ^ 10 * W.T i ^ (10 * A) * W.X i ^ (-((B.rank π + B.rank π' : ℕ) : ℝ) * w.re) *
            Real.exp (-(W.H c i) ^ 2 / 4) → u ≤ Q ^ 10 * W.T i ^ (10 * A) * Real.exp (-(W.H c i) ^ 2 / 4) := fun u hu =>
          hu.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) (hXle _)) (Real.exp_pos _).le)
        apply hab
        simp only [kindPointMembers, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact (hwt _ 1 (Real.exp_pos _).le zero_le_one ((hchi _ hi1).2 norms_le_uniformBound) (hchi _ hi2).1).trans (le_of_eq (by rw [mul_one]))
        · exact (hwt 1 _ zero_le_one (Real.exp_pos _).le (hchi _ hi1).1 ((hchi _ hi2).2 norms_le_uniformBound)).trans (le_of_eq (by rw [one_mul]))
  · obtain ⟨κ, s⟩ := ξ
    obtain ⟨κ₁, s₁⟩ := ξ₁
    simp only [groupPairFactor_shift_eq_prod_num_mul_inv hW]
    refine (prod_diff _ _ fun a ha => prod_diff _ _ fun b hb => ?_).mul_const _
    have h1 := hm a ha
    have h2 := members_bounds_of_onC hW hB hξ₁ b hb
    exact num_diff hW hB ⟨h1.1, h1.2.1, h1.2.2.1⟩ ⟨h2.1, h2.2.1, h2.2.2.1⟩
  · obtain ⟨κ, s⟩ := ξ
    obtain ⟨κ₁, s₁⟩ := ξ₁
    simp only [groupPairFactor_shift_eq_prod_num_mul_inv hW, norm_mul]
    have n1 : ‖((kindPointMembers (κ, s)).map fun a => ((kindPointMembers (κ₁, s₁)).map fun b => num W a b w).prod).prod‖ ≤ ((P * P) ^ 2) ^ 2 := by
      refine prod_bd _ _ (members_length_le_two _) (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hP1 hP1)) fun a ha => ?_
      refine prod_bd _ _ (members_length_le_two _) (one_le_mul_of_one_le_of_one_le hP1 hP1) fun b hb => ?_
      obtain ⟨p, r1, r2, r3⟩ := hm a ha
      obtain ⟨p', r1', r2', r3'⟩ := members_bounds_of_onC hW hB hξ₁ b hb
      rw [abs_le] at r3 r3' wim
      rw [num, norm_mul]
      gcongr
      · have e : (-a.2 - b.2 - 2 * w).re = -a.2.re - b.2.re - 2 * w.re := by simp
        refine hDLb _ _ (pool_star hW p) p' _ (by rw [e]; linarith) ?_ ?_ ?_
        · rw [e, abs_of_neg (by linarith)]; linarith
        · rw [e, abs_of_neg (by linarith)]; linarith
        · simp; rw [abs_le]; constructor <;> linarith
      · have e : (a.2 + b.2 + 2 * w).re = a.2.re + b.2.re + 2 * w.re := by simp
        refine hDLb _ _ p (pool_star hW p') _ (by rw [e]; linarith) ?_ ?_ ?_
        · rw [e, abs_of_pos (by linarith)]; linarith
        · rw [e, abs_of_pos (by linarith)]; linarith
        · simp; rw [abs_le]; constructor <;> linarith
    have hK : K₂ * W.T i ^ (1:ℝ) ≤ P := up _ _ hK₂.le (by simp only [Q]; linarith) (by linarith [abs_nonneg C₀])
    have n2 := ((h₂ i t2 M hM _ hξ).2 _ hξ₁).2.2.trans hK
    have n3 := ((h₂ i t2 M hM _ hξ₁).2 _ hξ).2.2.trans hK
    calc _ ≤ ((P * P) ^ 2) ^ 2 * (P * P) := by gcongr
      _ = P ^ 10 := by ring
      _ ≤ _ := hP10 10 le_rfl

end ArtinGaloisProofs.FactorSameGroup
