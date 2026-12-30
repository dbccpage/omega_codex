import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.UnipotentIntegrals.IntegrandIdentity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.UnipotentIntegrals.GaussianRegularisation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentIntegralInductiveStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem kk (j : ℕ) (hn : j + 3 ≤ n) (h : n - 2 - j = (n - 2 - (j + 1)) + 1) (W : GL (Fin n) 𝕜 → ℂ) (k : 𝕜ˣ → ℂ) (a : 𝕜ˣ)
    (g : GL (Fin n) 𝕜) (s t : 𝕜) (y : Fin (n - 2 - (j + 1)) → 𝕜) (ψ : 𝕜 → ℂ) (hψ : ∀ x, ψ (-x) = ψ x) :
    (md t : ℂ) * (R3 W k a g j (t, fun i => (Fin.cons (t * s) y : Fin ((n - 2 - (j + 1)) + 1) → 𝕜) (Fin.cast h i)) *
      ψ (-((Fin.cons (t * s) y : Fin ((n - 2 - (j + 1)) + 1) → 𝕜) (Fin.cast h ⟨0, by omega⟩) / t))) =
      R3 W k a (tv 0 (j + 2) s * g) (j + 1) (t, y) * ψ s := by
  rw [← mul_assoc, p3 j hn h]
  by_cases ht : t = 0
  · simp [R3, uk, ht]
  · have : (Fin.cons (t * s) y : Fin ((n - 2 - (j + 1)) + 1) → 𝕜) (Fin.cast h ⟨0, by omega⟩) = t * s := rfl
    rw [this, mul_div_cancel_left₀ _ ht, hψ]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem st2 (μ : Measure 𝕜) (hs1 : St_s1) (j : ℕ) (hn : j + 3 ≤ n) (W : GL (Fin n) 𝕜 → ℂ)
    (hW : ∀ y g : GL (Fin n) 𝕜, Uni y → W (y * g) = ek (1 * sup 0 y) * W g) (kL kR : 𝕜ˣ → ℂ) (a : 𝕜ˣ) (g : GL (Fin n) 𝕜)
    (hyp : ∀ g : GL (Fin n) 𝕜, ∫ p, L3 W kL a g j p ∂μ.prod (Measure.pi fun _ => μ) = ∫ p, R3 W kR a g j p ∂μ.prod (Measure.pi fun _ => μ))
    (r : 𝕜) :
    ∫ p : 𝕜 × (Fin j → 𝕜), L3 W kL a g (j + 1) (p.1, (Fin.last j).insertNth r p.2) ∂(μ.prod (Measure.pi fun _ => μ)) =
      ∫ p : 𝕜 × (Fin (n - 2 - j) → 𝕜), ek (r * -(p.2 ⟨0, by omega⟩ / p.1)) * R3 W kR a g j p ∂(μ.prod (Measure.pi fun _ => μ)) := by
  have e1 : (fun p : 𝕜 × (Fin j → 𝕜) => L3 W kL a g (j + 1) (p.1, (Fin.last j).insertNth r p.2)) = L3 W kL a (tv (j + 1) 0 r * g) j :=
    funext fun p => (p1 hs1 j hn W kL a g r p.1 p.2).symm
  have e2 : (fun p : 𝕜 × (Fin (n - 2 - j) → 𝕜) => ek (r * -(p.2 ⟨0, by omega⟩ / p.1)) * R3 W kR a g j p) = R3 W kR a (tv (j + 1) 0 r * g) j :=
    funext fun p => (p2 hs1 j hn W hW kR a g r p.1 p.2).symm
  rw [e1, e2, hyp]

theorem st5 (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (hsc : ∀ a : 𝕜, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal (md a)⁻¹ • μ)
    (j : ℕ) (hn : j + 3 ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (k : 𝕜ˣ → ℂ) (a : 𝕜ˣ) (g : GL (Fin n) 𝕜) (ψ : 𝕜 → ℂ) (hψ : ∀ x, ψ (-x) = ψ x)
    (hF : Integrable (fun p : 𝕜 × (Fin (n - 2 - j) → 𝕜) => R3 W k a g j p * ψ (-(p.2 ⟨0, by omega⟩ / p.1))) (μ.prod (Measure.pi fun _ => μ))) :
    ∫ p : 𝕜 × (Fin (n - 2 - j) → 𝕜), R3 W k a g j p * ψ (-(p.2 ⟨0, by omega⟩ / p.1)) ∂(μ.prod (Measure.pi fun _ => μ)) =
      ∫ s, (∫ p, R3 W k a (tv 0 (j + 2) s * g) (j + 1) p ∂μ.prod (Measure.pi fun _ => μ)) * ψ s ∂μ := by
  have hq : n - 2 - j = (n - 2 - (j + 1)) + 1 := by omega
  have cvv := cv μ hsc _ _ hq _ hF
  rw [← cvv.2, integral_prod _ cvv.1]
  congr 1; funext s
  rw [← integral_mul_const]
  congr 1; funext p
  exact kk j hn hq W k a g s p.1 p.2 ψ hψ

end GeneralLinearForms.Proofs₂.UnipotentIntegralInductiveStep
