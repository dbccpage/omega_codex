import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.UnipotentIntegrals.TransvectionFactorisation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentIntegralInductiveStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem p1 (hs1 : St_s1) (j : ℕ) (hn : j + 3 ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (k : 𝕜ˣ → ℂ) (a : 𝕜ˣ) (g : GL (Fin n) 𝕜) (r t : 𝕜) (z : Fin j → 𝕜) :
    L3 W k a (tv (j + 1) 0 r * g) j (t, z) = L3 W k a g (j + 1) (t, (Fin.last j).insertNth r z) := by
  by_cases ht : t = 0
  · simp [L3, uk, ht]
  · have := (hs1 𝕜 n j hn t r z (fun _ => 0) ht).1
    simp only [L3, Fin.insertNth_last', ← mul_assoc, this]

theorem p2 (hs1 : St_s1) (j : ℕ) (hn : j + 3 ≤ n) (W : GL (Fin n) 𝕜 → ℂ)
    (hW : ∀ y g : GL (Fin n) 𝕜, Uni y → W (y * g) = ek (1 * sup 0 y) * W g) (k : 𝕜ˣ → ℂ) (a : 𝕜ˣ) (g : GL (Fin n) 𝕜) (r t : 𝕜)
    (y : Fin (n - 2 - j) → 𝕜) :
    R3 W k a (tv (j + 1) 0 r * g) j (t, y) = ek (r * (-(y ⟨0, by omega⟩ / t))) * R3 W k a g j (t, y) := by
  by_cases ht : t = 0
  · simp [R3, uk, ht]
  · obtain ⟨v, hv, hsv, hvv⟩ := (hs1 𝕜 n j hn t r (fun _ => 0) y ht).2.1
    simp only [R3]
    rw [← mul_assoc (sg n * uj j t y), hvv, mul_assoc v, hW _ _ hv, hsv]
    have : (1 : 𝕜) * -(r / t * y ⟨0, by omega⟩) = r * (-(y ⟨0, by omega⟩ / t)) := by ring
    rw [this]; ring

theorem p3 (j : ℕ) (hn : j + 3 ≤ n) (h : n - 2 - j = (n - 2 - (j + 1)) + 1) (W : GL (Fin n) 𝕜 → ℂ) (k : 𝕜ˣ → ℂ) (a : 𝕜ˣ)
    (g : GL (Fin n) 𝕜) (s t : 𝕜) (y : Fin (n - 2 - (j + 1)) → 𝕜) :
    (md t : ℂ) * R3 W k a g j (t, fun i => (Fin.cons (t * s) y : Fin ((n - 2 - (j + 1)) + 1) → 𝕜) (Fin.cast h i)) =
      R3 W k a (tv 0 (j + 2) s * g) (j + 1) (t, y) := by
  by_cases ht : t = 0
  · simp [R3, uk, ht]
  · simp only [R3]
    rw [uj_cons_eq_uj_succ_mul_tv j hn h t s ht y]
    have hp := GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth.md_pos ht
    have e : md t ^ (-((n : ℝ) - 1) / 2 + ((j + 1 : ℕ) : ℝ) - 1) = md t * md t ^ (-((n : ℝ) - 1) / 2 + (j : ℝ) - 1) := by
      rw [show -((n : ℝ) - 1) / 2 + ((j + 1 : ℕ) : ℝ) - 1 = 1 + (-((n : ℝ) - 1) / 2 + (j : ℝ) - 1) by push_cast; ring,
        Real.rpow_add hp, Real.rpow_one]
    rw [e]; push_cast; simp only [mul_assoc]; ring

end GeneralLinearForms.Proofs₂.UnipotentIntegralInductiveStep
