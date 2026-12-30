import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.RankInduction

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangularInductiveStepSecond
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem main : St_v1 → MixedIntegrandIntegrable → RankStepFirstIteratedIntegral := by
  intro hv1 hv3m 𝕜 _ _ _ μ hμ n r h c W k k₀ hW hk hk₀ a g
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  set e : ℝ := -((n : ℝ) - 1) / 2 + r - 1 with he
  have hr : r ≤ n := by omega
  set Q : (Tri r → 𝕜) → 𝕜 × (Fin (n - 2 - r) → 𝕜) → ℂ := fun b' p =>
    W (up hr (lw b') * (sg n * uj r p.1 p.2 * g)) * TT n k a b' * wg k₀ (eps 𝕜 n * a 0) e p.1 with hQ
  have iQ : Integrable (Function.uncurry Q) ((Measure.pi fun _ => μ).prod (μ.prod (Measure.pi fun _ => μ))) := hv3m 𝕜 μ hμ n r h c W k k₀ hW hk hk₀ a (eps 𝕜 n * a 0) e g
  have pw : ∀ b' p, R3 W k₀ (a 0) ((sg n)⁻¹ * up hr (lw b') * sg n * g) r p * TT n k a b' = Q b' p := by
    intro b' p
    by_cases ht : p.1 = 0
    · simp [hQ, R3, wg, uk, ht]
    · by_cases hb : ∀ i, b' (dgT i) ≠ 0
      · have h2 := (hv1 𝕜 n r h p.1 0 b' p.2 0 ht hb).2.1
        have h3 : sg n * uj r p.1 p.2 * ((sg n)⁻¹ * up hr (lw b') * sg n * g) = up hr (lw b') * (sg n * uj r p.1 p.2 * g) := by
          rw [← mul_assoc (sg n * uj r p.1 p.2) _ g, h2, mul_assoc]
        simp only [hQ, R3, wg, h3]
        ring
      · simp only [not_forall, not_not] at hb
        obtain ⟨i, hi⟩ := hb
        have : TT n k a b' = 0 := by
          unfold TT
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [wg, uk, hi])
        simp [hQ, this]
  have pw2 : ∀ b' p, wg k₀ (eps 𝕜 n * a 0) e p.1 * L4 hr W (fun i => k i.succ) (fun i => a i.succ) (sg n * uj r p.1 p.2 * g) b' = Q b' p := by
    intro b' p
    have : L4 hr W (fun i => k i.succ) (fun i => a i.succ) (sg n * uj r p.1 p.2 * g) b' = W (up hr (lw b') * (sg n * uj r p.1 p.2 * g)) * TT n k a b' := rfl
    rw [this]; simp only [hQ]; ring
  have L : ∀ b', (∫ p, R3 W k₀ (a 0) ((sg n)⁻¹ * up hr (lw b') * sg n * g) r p ∂μ.prod (Measure.pi fun _ => μ)) * TT n k a b' = ∫ p, Q b' p ∂μ.prod (Measure.pi fun _ => μ) := fun b' => by
    rw [← integral_mul_const]; simp_rw [pw]
  have R : ∀ p : 𝕜 × (Fin (n - 2 - r) → 𝕜), wg k₀ (eps 𝕜 n * a 0) e p.1 * ∫ b', L4 hr W (fun i => k i.succ) (fun i => a i.succ) (sg n * uj r p.1 p.2 * g) b' ∂(Measure.pi fun _ => μ) =
      ∫ b', Q b' p ∂(Measure.pi fun _ => μ) := fun p => by
    rw [← integral_const_mul]; simp_rw [pw2]
  simp_rw [L, R]
  exact integral_integral_swap iQ

end GeneralLinearForms.Proofs₂.TriangularInductiveStepSecond
