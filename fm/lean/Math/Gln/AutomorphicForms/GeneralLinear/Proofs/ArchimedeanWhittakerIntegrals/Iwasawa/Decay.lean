import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Iwasawa.HeightBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem main : IwasawaDecompositionExists → LowerTriangularMinorBound → BlockLowerTriangularMinors → St_cc → St_dec := by
  intro hiw hdA hdB hcc 𝕜 _ n c W hW N
  obtain ⟨-, -, r, B, M0, hG⟩ := hW
  refine ⟨M0 (n * n * N + n * n * (n * r)) + 2 * (n * r) + 2 * N,
    (2 * n.factorial) ^ N * (n.factorial : ℝ) ^ (n * r) * |B (n * n * N + n * n * (n * r))|, fun g X R hR hg hL => ?_⟩
  obtain ⟨y, t, o, hy, ho, hX⟩ := hiw 𝕜 n X
  have h := hG g R hR hg (n * n * N + n * n * (n * r)) y t o hy ho
  obtain ⟨hρ1, hD1, hent, hh⟩ := geo hdA hdB hcc 𝕜 n X y o t hy ho hX hL _ _ rfl rfl
  set ρ := ∏ i : Fin n, (if i.val + 1 < n then 1 + ‖(rt t i).val‖ else 1)
  set D := ∏ i, max ‖X.val i i‖ ‖X.val i i‖⁻¹
  have e : ∏ i : Fin n, (if i.val + 1 < n then (1 + ‖(rt t i).val‖) ^ (n * n * N + n * n * (n * r)) else 1) = ρ ^ (n * n * N + n * n * (n * r)) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [e, ← hX] at h
  have hf1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.succ_le_of_lt n.factorial_pos
  have hA0 : 0 ≤ n.factorial * ρ ^ (n * n) * D ^ 2 := by positivity
  have hg0 : 0 ≤ hgt t := Finset.prod_nonneg fun j _ => le_max_of_le_left (norm_nonneg _)
  refine fin _ ρ D R n.factorial _ _ (n * n) N (n * r) _ (norm_nonneg _) hρ1 hD1 hR hf1 (abs_nonneg _) ?_ (norm_nonneg _) ?_
  · refine h.trans ?_
    rw [pow_mul]
    have h1 : hgt t ^ r ≤ ((n.factorial * ρ ^ (n * n) * D ^ 2) ^ n) ^ r := pow_le_pow_left₀ hg0 hh r
    have h2 : B (n * n * N + n * n * (n * r)) ≤ |B (n * n * N + n * n * (n * r))| := le_abs_self _
    have h3 : 0 ≤ R ^ M0 (n * n * N + n * n * (n * r)) := by positivity
    calc _ ≤ |B (n * n * N + n * n * (n * r))| * R ^ M0 (n * n * N + n * n * (n * r)) * hgt t ^ r :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 h3) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  · refine (pi_norm_le_iff_of_nonneg hA0).mpr fun a => (pi_norm_le_iff_of_nonneg hA0).mpr fun b => hent a b

end GeneralLinearForms.Proofs₂.IwasawaDecay
