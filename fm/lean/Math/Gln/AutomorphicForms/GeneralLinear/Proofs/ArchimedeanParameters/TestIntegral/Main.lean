import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.TestIntegral.Nonvanishing
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.IwasawaDecomposition

open Matrix MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterTestIntegral
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.SymmetricFunctions
variable {𝕜 : Type} [RCLike 𝕜] {N r m : ℕ}

theorem lower_block_one_zero (h : r ≤ N) : lw (1 : GL (Fin r) 𝕜) (0 : Fin r → Fin (N + 1 - r - 1) → 𝕜) = 1 := by
  rw [lw_eq_lowerBlockUnit h]; apply Units.ext; ext i j
  show lowerBlockMatrix 1 0 i j = (1 : Matrix (Fin N) (Fin N) 𝕜) i j
  rw [Matrix.one_apply]; unfold lowerBlockMatrix
  have h1 : (1 : GL (Fin r) 𝕜).inv = 1 := rfl
  by_cases hi : i.val < r <;> by_cases hj : j.val < r
  · simp only [dif_pos hi, dif_pos hj, h1, Matrix.one_apply]
    exact if_congr (by simp only [Fin.ext_iff]; omega) rfl rfl
  · have : i ≠ j := fun h => hj (h ▸ hi)
    simp [hi, hj, this]
  · have : i ≠ j := fun h => hi (h ▸ hj)
    simp [hi, hj, this]
  · simp [hi, hj]

theorem sup_small {u : GL (Fin N) 𝕜} {η : ℝ} (hu : ∀ a b, ‖(u.val - 1) a b‖ ≤ η) (hη : 0 ≤ η) :
    ‖GeneralLinearForms.SymmetricFunctions.sup 0 u‖ ≤ N * (N * η) := by
  unfold GeneralLinearForms.SymmetricFunctions.sup
  refine (norm_sum_le _ _).trans (sum_le_card fun a => (norm_sum_le _ _).trans (sum_le_card fun b => ?_))
  split_ifs with h
  · have hab : a ≠ b := by rintro rfl; omega
    have := hu a b
    rwa [Matrix.sub_apply, Matrix.one_apply, if_neg hab, sub_zero] at this
  · simpa using hη

theorem exists_norm_ek_sub_one_lt : ∃ δ : ℝ, 0 < δ ∧ ∀ z : 𝕜, ‖z‖ ≤ δ → ‖ek z - 1‖ < 1 / 4 := by
  have hc : Continuous (ek : 𝕜 → ℂ) := by
    unfold ek
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp RCLike.continuous_re))
  have h0 : ek (0 : 𝕜) = 1 := by simp [ek]
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := 0)) (1 / 4) (by norm_num)
  refine ⟨δ / 2, half_pos hδ, fun z hz => ?_⟩
  have := h (x := z) (by rw [dist_zero_right]; linarith)
  rwa [h0, dist_eq_norm] at this

theorem det_ne (x : GL (Fin r) 𝕜) : x.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero

theorem L_cont : Continuous fun x : GL (Fin r) 𝕜 => Real.log (md x.val.det) :=
  Continuous.log (modulus_continuous₂.comp Units.continuous_val.matrix_det) fun x => (md_pos (det_ne x)).ne'

def TestIntegrand (a : GL (Fin N) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) : ℂ × GL (Fin r) 𝕜 × (Fin r → Fin (N + 1 - r - 1) → 𝕜) → ℂ :=
  fun q => a (lw q.2.1 q.2.2) * W' q.2.1 * mp q.2.1.val.det q.1
def Ph' (a : GL (Fin N) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) : ℂ × GL (Fin r) 𝕜 × (Fin r → Fin (N + 1 - r - 1) → 𝕜) → ℂ :=
  fun q => a (lw q.2.1 q.2.2) * W' q.2.1 * (Real.log (md q.2.1.val.det) * mp q.2.1.val.det q.1)

theorem mp_cont : Continuous fun q : ℂ × GL (Fin r) 𝕜 × (Fin r → Fin m → 𝕜) => mp q.2.1.val.det q.1 := by
  unfold mp
  exact Complex.continuous_exp.comp (continuous_fst.mul (Complex.continuous_ofReal.comp
    (L_cont.comp (continuous_fst.comp continuous_snd))))

theorem continuous_Ph_pair (h : r ≤ N) {a : GL (Fin N) 𝕜 → ℂ} {W' : GL (Fin r) 𝕜 → ℂ} (ha : Continuous a) (hW : Continuous W') :
    Continuous (TestIntegrand a W') ∧ Continuous (Ph' a W') := by
  have h1 : Continuous fun q : ℂ × GL (Fin r) 𝕜 × (Fin r → Fin (N + 1 - r - 1) → 𝕜) => a (lw q.2.1 q.2.2) * W' q.2.1 :=
    (ha.comp ((continuous_lower_block h).comp continuous_snd)).mul (hW.comp (continuous_fst.comp continuous_snd))
  exact ⟨h1.mul mp_cont, h1.mul ((Complex.continuous_ofReal.comp
    (L_cont.comp (continuous_fst.comp continuous_snd))).mul mp_cont)⟩

theorem hasDerivAt_Ph (a : GL (Fin N) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (s : ℂ) (x : GL (Fin r) 𝕜)
    (Y : Fin r → Fin (N + 1 - r - 1) → 𝕜) : HasDerivAt (fun s => TestIntegrand a W' (s, x, Y)) (Ph' a W' (s, x, Y)) s := by
  have h1 := (((hasDerivAt_id s).mul_const ((Real.log (md x.val.det) : ℝ) : ℂ)).cexp).const_mul (a (lw x Y) * W' x)
  have h2 : HasDerivAt (fun s => TestIntegrand a W' (s, x, Y)) _ s := h1
  refine h2.congr_deriv ?_
  simp only [Ph', mp, id, one_mul]; ring

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂ → St_bI := by
  intro _ hiw 𝕜 _ _ _ μ hμ N r h ν hν W' s₁ c hW hW1
  obtain ⟨hK, _, hUK, _, _⟩ := hiw 𝕜 r
  have := hμ
  have : IsProbabilityMeasure ν := hν.1
  have i0 : SigmaFinite μ := inferInstance
  have i1 : (Measure.pi fun _ : Fin (N + 1 - r - 1) => μ).IsAddHaarMeasure := inferInstance
  have i2 : SigmaFinite (Measure.pi fun _ : Fin (N + 1 - r - 1) => μ) := inferInstance
  have i3 : (muM μ r (N + 1 - r - 1)).IsAddHaarMeasure := by unfold muM; infer_instance
  have i4 : SigmaFinite (muM μ r (N + 1 - r - 1)) := by unfold muM; infer_instance
  have hf : Continuous fun x : GL (Fin r) 𝕜 => W' x * mp x.val.det s₁ / W' 1 := by
    refine (hW.mul ?_).div_const _
    unfold mp
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp L_cont))
  have hV : (fun x : GL (Fin r) 𝕜 => W' x * mp x.val.det s₁ / W' 1) ⁻¹' Metric.ball 1 (1 / 4) ∈ 𝓝 1 := by
    refine hf.continuousAt.preimage_mem_nhds ?_
    have : W' 1 * mp (1 : GL (Fin r) 𝕜).val.det s₁ / W' 1 = 1 := by
      rw [Units.val_one, det_one, mp_one, mul_one, div_self hW1]
    rw [this]; exact Metric.ball_mem_nhds _ (by norm_num)
  obtain ⟨δ, hδ, hδV⟩ := nhds_one hV
  obtain ⟨δ', hδ', hek⟩ := exists_norm_ek_sub_one_lt (𝕜 := 𝕜)
  have hD : 0 < ‖c‖ * (N * N) + 1 := by positivity
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧ η ≤ δ' / (‖c‖ * (N * N) + 1) :=
    ⟨min δ (δ' / (‖c‖ * (N * N) + 1)), lt_min hδ (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ε, hε, Hs⟩ := supp (𝕜 := 𝕜) h η hη
  refine ⟨ε, hε, fun a ha ha1 hau hasup => ?_⟩
  obtain ⟨c1, c2⟩ := continuous_Ph_pair h ha hW
  have hbox : ∀ (t : Fin r → 𝕜ˣ) o (Y : Fin r → Fin (N + 1 - r - 1) → 𝕜), IsUnitaryGL o → a (lw (dg t * o) Y) ≠ 0 →
      (∀ i, 1 / 2 ≤ ‖(t i).val‖ ∧ ‖(t i).val‖ ≤ 2) ∧ ∀ c d, ‖Y c d‖ ≤ 1 := by
    intro t o Y ho h0
    obtain ⟨u, σ, τ, hu, hσ, hl, _, _⟩ := hasup _ h0
    exact (Hs t o Y u σ ho hu hσ hl).2.2.2
  have s1 : Sp (TestIntegrand a W') := fun s t o Y ho h0 =>
    hbox t o Y ho (left_ne_zero_of_mul (left_ne_zero_of_mul h0))
  have s2 : Sp (Ph' a W') := fun s t o Y ho h0 =>
    hbox t o Y ho (left_ne_zero_of_mul (left_ne_zero_of_mul h0))
  refine ⟨fun s => integrable_parametrisedIntegrand ν _ _ hK hν.2.1 _ c1 s1 s, differentiable_integral_parametrisedIntegrand ν _ _ hK hν.2.1 _ _ c1 c2 s1 s2 (hasDerivAt_Ph a W'),
    posJ ν _ _ hK hν.2.1 (fun V hV => nu_pos hν hK (fun o ho => (hUK o ho).2.2.1) hV) _ c1 s1 s₁ (W' 1) hW1 ?_ ?_⟩
  · intro t o Y ho
    by_cases h0 : a (lw (dg t * o) Y) = 0
    · simp [TestIntegrand, h0]
    · obtain ⟨u, σ, τ, hu, hσ, hl, hτ, haσ⟩ := hasup _ h0
      obtain ⟨k1, k2, k3, _, _⟩ := Hs t o Y u σ ho hu hσ hl
      have e1 : TestIntegrand a W' (s₁, dg t * o, Y) / W' 1 = ek (c * GeneralLinearForms.SymmetricFunctions.sup 0 u) *
          (W' (dg t * o) * mp (dg t * o).val.det s₁ / W' 1) * (τ : ℂ) := by
        simp only [TestIntegrand]; rw [hl, hau u σ hu, haσ]; ring
      rw [e1, Complex.re_mul_ofReal]
      refine mul_nonneg (re_pos (hek _ ?_) ?_) hτ
      · rw [norm_mul]
        have h3 := sup_small k1 hη.le
        have h4 := (le_div_iff₀ hD).1 hη2
        have h5 := mul_le_mul_of_nonneg_left h3 (norm_nonneg c)
        nlinarith
      · have := hδV (dg t * o) (fun a b => (k3 a b).trans hη1) (fun a b => (k2 a b).trans hη1)
        rwa [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at this
  · simp only [TestIntegrand]
    rw [lower_block_one_zero h, ha1, Units.val_one, det_one, mp_one]; ring

end GeneralLinearForms.Proofs₂.ParameterTestIntegral
