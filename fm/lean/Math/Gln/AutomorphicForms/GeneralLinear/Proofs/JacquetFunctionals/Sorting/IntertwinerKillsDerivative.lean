import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Sorting.BruhatDecay

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedFunctionDecay
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanWhittakerIntegrals
open GeneralLinearForms.Proofs₂.BolIdentity

theorem main : St_k1 → ChainRuleAlongCurve → InducedSpaceStability → St_k2 → ElementaryMatricesGenerateUnipotent → St_D → BolLemma → BorelFunctionalIntertwiningMap → SimpleRootIntertwiningIntegral → SimpleRootBruhatDecomposition → ExponentListShiftRules → St_ND0 := by
  intro k1 _ k1d _ el sD bol ind1 ell1 bru _ μ n c p q ρ k L ℓ ℓ₀ hμ hpq hρ hk hB hA hD hl f hf
  have hne : p ≠ q := fun h => by rw [h] at hpq; omega
  have := hμ.1
  obtain ⟨ctk, hDf⟩ := (sD n p q k).2 ℓ hD
  have bt := bol n p q k L ℓ hpq hk hB hD
  have hF := (ind1 ℂ n L (adL n p q k L) ℓ (ctk L) bt f hf).1
  have hB' := congrArg Complex.re hB
  simp only [rB, rA, dd2] at hB' hA
  norm_num at hB' hA
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  have ha : -2 * (L.getD p 0 - L.getD q 0).2.re - 2 < (k : ℝ) - 2 := by
    simp only [Prod.snd_sub, sub_re, List.getD_eq_getElem?_getD]; linarith
  have hre : 0 < ((adL n p q k L).getD p 0 - (adL n p q k L).getD q 0).2.re := by
    rw [adjustedList_getD, adjustedList_getD, if_pos rfl, if_neg hne.symm, if_pos rfl]
    simp only [Prod.snd_sub, Prod.snd_add, sub_re, add_re, List.getD_eq_getElem?_getD]
    norm_num
    linarith
  funext g
  have hR := (k1d ℂ n _ _ _ hF hF).2.2.2.2 g
  obtain ⟨I1, E1⟩ := ell1 ℂ μ n c p q ρ hμ hpq hρ (adL n p q k L) hre _ hR
  show ℓ₀ (fun x => functionalRightTranslate ℓ f (x * g)) = 0
  rw [hl _ hR.1, E1]
  have e : ∀ y, functionalRightTranslate ℓ f (transpositionMatrix₂ p q * ex (single p q y) * g) = db^[k] (LeftExpTranslate q p f (transpositionMatrix₂ p q * g)) y := by
    intro y; rw [hDf f hf.1, ← ex_single_mul_sw el hne, mul_assoc, iterate_antiholomorphicLeftField_eq_iterate_dbar el hne.symm hf.1]
  simp only [e] at I1 ⊢
  obtain ⟨C, hC⟩ := decay k1 el bru p q hpq L f hf g
  rw [van μ _ (so_Fg el hne.symm hf.1 _) k hk I1 C _ ha (fun y hy => by
    unfold LeftExpTranslate; rw [← mul_assoc, ex_single_mul_sw el hne]; exact hC y hy), mul_zero]

end GeneralLinearForms.Proofs₂.InducedFunctionDecay
