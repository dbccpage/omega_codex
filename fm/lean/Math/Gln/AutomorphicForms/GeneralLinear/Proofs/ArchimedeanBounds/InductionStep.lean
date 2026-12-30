import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.PointwiseBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanBounds_step
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.Proofs₂.ArchimedeanConvolutionBound
theorem main : ReductionTheory.St_mat → ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂ → PoincareParseval.St_cof → ArchimedeanBounds.CapelliOperatorSmoothEquivariant → ArchimedeanBounds.St_der → ArchimedeanBounds.St_gain → ArchimedeanBounds.St_step := by
  intro hm iw cof cps der gain 𝕜 _ m ν lam l α₁ α₂ Y W σ σ' h0 hν hq hl hz h1 h2 hσ p0 p1 p2 hW hP
  obtain ⟨l, rfl⟩ := Quotient.exists_rep l
  have := hν.1
  intro Ω₀ h₀
  obtain ⟨Ω, hΩ, hex⟩ := extract hm ν lam hq σ' α₂ h2 Ω₀ h₀
  obtain ⟨s, s1, s2⟩ := exists_between (max_lt hσ p1)
  rw [max_lt_iff] at s1
  have d1 : (0 : ℝ) < dd 𝕜 := by exact_mod_cast realDegree_pos₄
  have d2 : (dd 𝕜 : ℝ) ≤ 2 := by exact_mod_cast realDegree_le_two
  have m0 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (max ((m : ℝ) ^ 2 * (|dd 𝕜 * (s - σ)| + dd 𝕜 * (s - σ))) ((m : ℝ) ^ 2 * (|dd 𝕜 * (σ' - σ)| + 1 / (2 * m ^ 2))))
  rw [max_le_iff] at hN
  obtain ⟨C, Ω', hΩ', hg⟩ := gain 𝕜 m ν α₁ l N Ω hν h1 hΩ
  obtain ⟨D, hD⟩ := hP Ω' hΩ'
  have hb : ∀ t : Fin m → 𝕜ˣ, 0 < bd (dd 𝕜) σ t := fun t => by rw [bd_eq]; positivity
  obtain ⟨C₁, c1, n1⟩ := nwb hm iw cof lam hq h0 σ s (dd 𝕜 * (s - σ)) N 0 (mul_pos d1 (by linarith)) (by simp) hN.1 (|C| * |D|) (by positivity)
  obtain ⟨C₂, c2, n2⟩ := nwb hm iw cof lam hq h0 σ σ' (1 / (2 * m ^ 2)) N 1 (by positivity) (by
    have e : (m : ℝ) ^ 2 * (1 / (4 * m ^ 2)) = 1 / 4 := by field_simp
    have e' : (m : ℝ) ^ 2 * (1 / (2 * m ^ 2)) = 1 / 2 := by field_simp
    have a : (m : ℝ) ^ 2 * (σ - σ') ≤ 1 / 4 := by rw [← e]; gcongr; linarith
    have := mul_le_mul_of_nonneg_left a d1.le
    push_cast; nlinarith) hN.2 (|C| * |D|) (by positivity)
  obtain ⟨C₃, c3, n3⟩ := lowT lam hl (σ' - 1 / 2) (s - 1 / 2) (l.map fun z => -z - 1 / 2) (by linarith) (by linarith) (by linarith) (by
    intro z hz'
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz'
    obtain ⟨j, hj⟩ := hz w hw
    exact ⟨-j - 1, by simp; linarith⟩)
  obtain ⟨C₄, h4⟩ := hex (C₃ * C₂) (ENNReal.mul_ne_top c3 c2)
  refine ⟨C₄, fun y t o ho => h4 _ (cps 𝕜 _ [] _ ((der 𝕜 _ ν α₁ hν h1).1 _ (hW y).1)).1 (fun x hx => ?_) t o ho⟩
  obtain ⟨g1, g2, g3⟩ := hg (W y) (hW y) x hx _ rfl
  have g4 := cps 𝕜 _ (l.map fun z => -z - 1 / 2) _ g1
  have g5 := fun t o ho => g3 t o (|D| * bd (dd 𝕜) σ t) ho fun o' ho' => (hD y t o' ho').trans (by gcongr; exacts [(hb t).le, le_abs_self _])
  have g6 : ∀ t, C * (|D| * bd (dd 𝕜) σ t) ≤ |C| * |D| * bd (dd 𝕜) σ t := fun t => by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (abs_nonneg _) (hb t).le)
  refine ⟨g2, (n3 _ g1 g4.1 g2 (ne_top_of_le_ne_top c1 (n1 _ g2 fun t o ho i κ => ?_))).trans (mul_le_mul_right (n2 _ (g4.2.2.1 g2) fun t o ho i κ => ?_) _)⟩
  · rw [pow_zero, mul_one]; exact (g5 t o ho i κ).1.trans (g6 t)
  · rw [pow_one]; exact (g5 t o ho i κ).2.trans (mul_le_mul_of_nonneg_right (g6 t) (by positivity))

end GeneralLinearForms.Proofs₂.ArchimedeanBounds_step
