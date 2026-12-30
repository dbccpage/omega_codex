import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.JacquetIntegrals.SphericalMajorant

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetIntegralConvergence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.JacquetFunctionals

theorem tot (hnq : UnipotentRadicalCoordinates) (μ : Measure ℝ) (hμ : μ.IsAddHaarMeasure) (n₁ n₂ : ℕ) {L : List CharacterEntry} {f' : GL (Fin (n₁ + n₂)) ℝ → ℂ}
    (hf : f' ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) L) (g : GL (Fin (n₁ + n₂)) ℝ) :
    TT μ (n₁ + n₂) f' g = ∫⁻ v, ∫⁻ p : ({p : Fin n₁ × Fin n₁ // p.1 < p.2} → ℝ) × ({p : Fin n₂ × Fin n₂ // p.1 < p.2} → ℝ),
      ‖f' (bl (wl n₁ * nN p.1) (wl n₂ * nN p.2) * (lo v * blockSwap₃ n₁ n₂ * g))‖ₑ ∂((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) ∂muM μ n₂ n₁ := by
  have : SigmaFinite (muM μ n₂ n₁) := by unfold muM; infer_instance
  obtain ⟨e, he, hd⟩ := hnq μ inferInstance hμ n₁ n₂
  set G : (({p : Fin n₁ × Fin n₁ // p.1 < p.2} → ℝ) × ({p : Fin n₂ × Fin n₂ // p.1 < p.2} → ℝ)) × (Fin n₂ → Fin n₁ → ℝ) → ℝ≥0∞ :=
    fun p => ‖f' (bl (wl n₁ * nN p.1.1) (wl n₂ * nN p.1.2) * (lo p.2 * blockSwap₃ n₁ n₂ * g))‖ₑ with hG
  have e1 : ∀ z, ‖f' (wl (n₁ + n₂) * nN z * g)‖ₑ = G (e z) := fun z => by
    rw [hG, (hd z).1]; simp only [mul_assoc]
  have hm : Measurable G := by
    have : G = (fun z => ‖f' (wl (n₁ + n₂) * nN z * g)‖ₑ) ∘ e.symm := by
      funext p; simp only [Function.comp, e1, MeasurableEquiv.apply_symm_apply]
    rw [this]; exact (ms hf g).comp e.symm.measurable
  unfold TT
  simp only [e1]
  rw [he.lintegral_comp_emb e.measurableEmbedding G, lintegral_prod_symm _ hm.aemeasurable]

theorem main : JacquetFunctionals.St_k2 → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanRankinSelberg.St_sph → UnipotentRadicalCoordinates → JacquetIntegralConvergenceBound → UnipotentAbsIntegralTransform → RadicalIntegralConvergence := by
  intro hk2 _ hsph hnq hgk hgkn μ hμ n₁ n₂ e₁ e₂ he₁ he₂ he
  have hH := hμ.1
  set E₁ : ℕ → ℝ := fun k => e₁ (n₁ - 1 - k) + (n₂ : ℝ) / 2 with hE₁
  set E₂ : ℕ → ℝ := fun k => e₂ (n₂ - 1 - k) - (n₁ : ℝ) / 2 with hE₂
  set E' : ℕ → ℝ := ap n₁ (fun k => e₁ (n₁ - 1 - k)) (fun k => e₂ (n₂ - 1 - k)) with hE'
  obtain ⟨f', mf, sf⟩ := hsph (n₁ + n₂) E'
  obtain ⟨s₁, m₁, hs₁⟩ := hsph n₁ E₁
  obtain ⟨s₂, m₂, hs₂⟩ := hsph n₂ E₂
  have sf' : Sp (n₁ + n₂) E' f' := sf
  have hs₁' : Sp n₁ E₁ s₁ := hs₁
  have hs₂' : Sp n₂ E₂ s₂ := hs₂
  have h1 : ∀ i, i < n₁ → E' i = E₁ i - (n₂ : ℝ) / 2 := fun i hi => by simp only [hE', hE₁, ap, if_pos hi]; ring
  have h2 : ∀ k, k < n₂ → E' (n₁ + k) = E₂ k + (n₁ : ℝ) / 2 := fun k _ => by
    simp only [hE', hE₂, ap, if_neg (by omega : ¬ n₁ + k < n₁), Nat.add_sub_cancel_left]; ring
  have h3 : ∀ i, i < n₁ → ap n₁ e₁ e₂ i = E₁ (n₁ - 1 - i) - (n₂ : ℝ) / 2 := fun i hi => by
    simp only [hE₁, ap, if_pos hi, show n₁ - 1 - (n₁ - 1 - i) = i by omega]; ring
  have h4 : ∀ k, k < n₂ → ap n₁ e₁ e₂ (n₁ + k) = E₂ (n₂ - 1 - k) + (n₁ : ℝ) / 2 := fun k hk => by
    simp only [hE₂, ap, if_neg (by omega : ¬ n₁ + k < n₁), Nat.add_sub_cancel_left, show n₂ - 1 - (n₂ - 1 - k) = k by omega]; ring
  have c1 : ∀ a b, a < b → b < n₁ → E₁ b < E₁ a := fun a b hab hb => by
    have := he₁ (n₁ - 1 - b) (n₁ - 1 - a) (by omega) (by omega)
    simp only [hE₁]; linarith
  have c2 : ∀ a b, a < b → b < n₂ → E₂ b < E₂ a := fun a b hab hb => by
    have := he₂ (n₂ - 1 - b) (n₂ - 1 - a) (by omega) (by omega)
    simp only [hE₂]; linarith
  have c3 : ∀ a b, a < b → b < n₁ + n₂ → E' b < E' a := fun a b hab hb => by
    simp only [hE', ap]
    by_cases hb1 : b < n₁
    · rw [if_pos hb1, if_pos (by omega)]; exact he₁ _ _ (by omega) (by omega)
    · rw [if_neg hb1]
      by_cases ha1 : a < n₁
      · rw [if_pos ha1]; exact he _ _ (by omega) (by omega)
      · rw [if_neg ha1]; exact he₂ _ _ (by omega) (by omega)
  have h5 : ∀ t : Fin (n₁ + n₂) → ℝˣ, pw (n₁ + n₂) (fun k => E' (n₁ + n₂ - 1 - k)) t = pw (n₁ + n₂) (ap n₂ e₂ e₁) t := fun t => by
    unfold pw
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi := i.2
    congr 3
    simp only [hE', ap]
    by_cases h : i.val < n₂
    · rw [if_pos h, if_neg (by omega)]; congr 1; omega
    · rw [if_neg h, if_pos (by omega)]; congr 1; omega
  set c := TT μ n₁ s₁ 1 * TT μ n₂ s₂ 1 with hc
  have hc0 : c ≠ 0 := mul_ne_zero (tt_ne hk2 μ hH n₁ E₁ m₁ hs₁') (tt_ne hk2 μ hH n₂ E₂ m₂ hs₂')
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top (tt_fin hk2 hgk μ hH n₁ E₁ c1 m₁ hs₁') (tt_fin hk2 hgk μ hH n₂ E₂ c2 m₂ hs₂')
  have hT := tt_fin hk2 hgk μ hH (n₁ + n₂) E' c3 mf sf'
  refine ⟨(TT μ (n₁ + n₂) f' 1 / c).toReal, fun Φ _ hΦ y t o hy ho => ?_⟩
  have k1 : (∫⁻ v, Φ (lo v * blockSwap₃ n₁ n₂ * (y * dg t * o)) ∂muM μ n₂ n₁) * c ≤ TT μ (n₁ + n₂) f' (y * dg t * o) := by
    rw [tot hnq μ hH n₁ n₂ mf, mul_comm, ← lintegral_const_mul' _ _ hct]
    refine lintegral_mono fun v => ?_
    obtain ⟨y', t', o', a1, a2, a3⟩ := exists_iwasawa_decomposition_real hk2 (lo v * blockSwap₃ n₁ n₂ * (y * dg t * o))
    rw [a3, psi hk2 hgkn μ hH n₁ n₂ E' E₁ E₂ (ap n₁ e₁ e₂) h1 h2 h3 h4 sf' hs₁' hs₂' m₁ m₂ y' t' o' a1 a2, mul_comm]
    exact mul_le_mul_left (hΦ y' t' o' a1 a2) _
  rw [tt_eq hgkn μ hH (n₁ + n₂) E' mf y t o hy, TT_unitary_eq_TT_one hk2 μ _ E' sf' o ho, h5] at k1
  have k2 := (ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hct)).2 k1
  refine k2.trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (ENNReal.div_ne_top hT hc0), mul_div_assoc, mul_comm]
  rfl

end GeneralLinearForms.Proofs₂.JacquetIntegralConvergence
