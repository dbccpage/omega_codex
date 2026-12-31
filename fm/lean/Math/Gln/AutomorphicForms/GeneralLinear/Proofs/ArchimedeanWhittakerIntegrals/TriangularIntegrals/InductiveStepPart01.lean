import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.RankInduction
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.UnipotentIntegrals.ShearSubstitution

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.TriangularInductiveStepFirst
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n r : ℕ}

theorem jt0 (t : 𝕜) (z : Fin r → 𝕜) (b' : Tri r → 𝕜) : jt t z b' (dgT 0) = t := by simp [jt, dgT]

theorem jtS (t : 𝕜) (z : Fin r → 𝕜) (b' : Tri r → 𝕜) (i : Fin r) : jt t z b' (dgT i.succ) = b' (dgT i) := by simp [jt, dgT]

theorem triangular_integrand_factorisation (hv1 : St_v1) (h : r + 1 < n) (hr : r ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (k : Fin (r + 1) → 𝕜ˣ → ℂ) (a : Fin (r + 1) → 𝕜ˣ)
    (g : GL (Fin n) 𝕜) (t : 𝕜) (z : Fin r → 𝕜) (b' : Tri r → 𝕜) :
    L4 h.le W k a g (jt t z b') = L3 W (k 0) (a 0) ((sg n)⁻¹ * up hr (lw b') * sg n * g) r (t, z) * TT n k a b' := by
  unfold L4 L3 TT wg
  rw [Fin.prod_univ_succ, jt0]
  simp only [jtS]
  by_cases ht : t = 0
  · simp [uk, ht]
  by_cases hb : ∀ i, b' (dgT i) ≠ 0
  · rw [(hv1 𝕜 n r h t z b' (fun _ => 0) (fun _ _ => 0) ht hb).1]
    simp only [mul_assoc]
  · push Not at hb
    obtain ⟨i, hi⟩ := hb
    have : ∏ i : Fin r, uk (fun u => k i.succ (a i.succ * u)) (b' (dgT i)) * ((md (b' (dgT i)) ^ (-((n : ℝ) - 1) / 2 - 1) : ℝ) : ℂ) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [uk, hi])
    rw [this]; simp

theorem main : St_v1 → St_v2 → St_v3 → RankStepLeftIntegral := by
  intro hv1 hv2 hv3 𝕜 _ _ _ μ hμ n r h c W k hW hk a g
  have := hμ
  obtain ⟨_, mp⟩ := hv2 𝕜 μ hμ r
  have i0 := (hv3 𝕜 μ hμ n (r + 1) h c W k hW hk a g).1
  have s1 := GeneralLinearForms.Proofs₂.UnipotentIntegralInductiveStep.mp_int mp _ i0
  have s2 := GeneralLinearForms.Proofs₂.UnipotentIntegralInductiveStep.mp_int
    (measurePreserving_prodAssoc μ (Measure.pi fun _ : Fin r => μ) (Measure.pi fun _ : Tri r => μ)) _ s1.1
  rw [← s1.2, ← s2.2, integral_prod_symm _ s2.1]
  congr 1; funext b'
  rw [← integral_mul_const]
  congr 1; funext p
  exact triangular_integrand_factorisation hv1 h (by omega) W k a g p.1 p.2 b'

end GeneralLinearForms.Proofs₂.TriangularInductiveStepFirst
