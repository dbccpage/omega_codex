import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.StripSplitting.TransformJump

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting.StripSplitting
noncomputable section

theorem additiveSplittingStrips_of_shift_of_parametric (hS : Shift_Cut) (hP : Par_Cut) : AdditiveSplittingStrips := by
  intro E _ _ _ al c c' be h1 h2 h3 f hf
  have hI : OpenVerticalStrip al c' ∩ OpenVerticalStrip c be = OpenVerticalStrip c c' := by
    ext u
    exact ⟨fun h => ⟨h.2.1, h.1.2⟩, fun h => ⟨⟨h1.trans h.1, h.2⟩, ⟨h.1, h.2.trans h3⟩⟩⟩
  rw [hI] at hf ⊢
  obtain ⟨hd, B, hb⟩ := hf
  obtain ⟨ρ, hρ, hc⟩ : ∃ ρ : ℝ, 0 < ρ ∧ c' = c + 4 * ρ := ⟨(c' - c) / 4, by linarith, by ring⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = be - c + 1 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = c + ρ := ⟨_, rfl⟩
  obtain ⟨b, hb'⟩ : ∃ b : ℝ, b = c + 3 * ρ := ⟨_, rfl⟩
  have hM0 : 0 < M := by linarith
  have jump := lineTransform_jump hS M c c' B a b (by linarith) f hd hb (by linarith) (by linarith)
  generalize (VerticalKernelIntegral M 1 - VerticalKernelIntegral M (-(M / 2)))⁻¹ = k at jump
  have ba : ∀ y : ℝ, ‖f (a + y * Complex.I)‖ ≤ B := fun y => hb _ (ofReal_add_mul_I_mem_strip c c' a y (by linarith) (by linarith))
  have bb : ∀ y : ℝ, ‖f (b + y * Complex.I)‖ ≤ B := fun y => hb _ (ofReal_add_mul_I_mem_strip c c' b y (by linarith) (by linarith))
  have da : DifferentiableOn ℂ (fun z : ℂ => k • TT M a f z) (OpenVerticalStrip a be) :=
    (differentiableOn_lineTransform hP M a B hM0 f (continuous_on_verticalLine_of_differentiableOn c c' a (by linarith) (by linarith) f hd) ba _ (isOpen_strip₂ a be)
      fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩).const_smul k
  have db : DifferentiableOn ℂ (fun z : ℂ => k • TT M b f z) (OpenVerticalStrip al b) :=
    (differentiableOn_lineTransform hP M b B hM0 f (continuous_on_verticalLine_of_differentiableOn c c' b (by linarith) (by linarith) f hd) bb _ (isOpen_strip₂ al b)
      fun z hz => ⟨by linarith [hz.2], by linarith [hz.2]⟩).const_smul k
  obtain ⟨K, hK⟩ := norm_lineTransform_le (E := E) M ρ B hM0 hρ
  have na : ∀ z : ℂ, ¬ z.re < c + 2 * ρ → z.re < be → ‖k • TT M a f z‖ ≤ ‖k‖ * K := fun z z1 z2 => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left
      (hK a f z ba (by linarith [neg_le_abs (a - z.re)]) (by linarith)) (norm_nonneg _)
  have nb : ∀ z : ℂ, z.re < c + 2 * ρ → ‖k • TT M b f z‖ ≤ ‖k‖ * K := fun z z1 => by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left
      (hK b f z bb (by linarith [le_abs_self (b - z.re)]) (by linarith)) (norm_nonneg _)
  have hB : 0 ≤ B := (norm_nonneg _).trans (ba 0)
  refine ⟨fun z : ℂ => if z.re < c + 2 * ρ then k • TT M b f z else f z + k • TT M a f z,
    fun z : ℂ => if z.re < c + 2 * ρ then f z - k • TT M b f z else -(k • TT M a f z),
    ⟨?_, B + ‖k‖ * K, fun z hz => ?_⟩, ⟨?_, B + ‖k‖ * K, fun z hz => ?_⟩, fun z hz => ?_⟩
  · refine differentiableOn_of_eqOn_open_cover _ (OpenVerticalStrip al b) (OpenVerticalStrip a c') (isOpen_strip₂ _ _) (isOpen_strip₂ _ _) (fun z hz => ?_) _ _ _ db
      ((hd.mono fun z hz => ⟨by linarith [hz.1], hz.2⟩).add (da.mono fun z hz => ⟨hz.1, hz.2.trans h3⟩))
      (fun z hz => ?_) fun z hz => ?_
    · rcases lt_or_ge z.re b with h | h
      exacts [Or.inl ⟨hz.1, h⟩, Or.inr ⟨by linarith, hz.2⟩]
    · split_ifs with h
      exacts [rfl, (jump z ⟨by linarith, hz.2⟩).symm]
    · split_ifs with h
      exacts [jump z ⟨hz.1, by linarith⟩, rfl]
  · dsimp only
    split_ifs with h
    · linarith [nb z h]
    · exact (norm_add_le _ _).trans (add_le_add (hb z ⟨by linarith, hz.2⟩) (na z h (hz.2.trans h3)))
  · refine differentiableOn_of_eqOn_open_cover _ (OpenVerticalStrip c b) (OpenVerticalStrip a be) (isOpen_strip₂ _ _) (isOpen_strip₂ _ _) (fun z hz => ?_) _ _ _
      ((hd.mono fun z hz => ⟨hz.1, by linarith [hz.2]⟩).sub (db.mono fun z hz => ⟨h1.trans hz.1, hz.2⟩)) da.neg
      (fun z hz => ?_) fun z hz => ?_
    · rcases lt_or_ge z.re b with h | h
      exacts [Or.inl ⟨hz.1, h⟩, Or.inr ⟨by linarith, hz.2⟩]
    · split_ifs with h
      · rfl
      · simp [jump z ⟨by linarith, hz.2⟩]
    · split_ifs with h
      · simp [jump z ⟨hz.1, by linarith⟩]
      · rfl
  · dsimp only
    split_ifs with h
    · exact (norm_sub_le _ _).trans (add_le_add (hb z ⟨hz.1, by linarith⟩) (nb z h))
    · rw [norm_neg]
      linarith [na z h hz.2]
  · dsimp only
    split_ifs <;> simp

end
end AbsoluteGrothendieck.BanachHolomorphicSplitting.StripSplitting
