import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.FirstRow.ShellFactorIntegral
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.GodementJacquetLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.RowBlockIntegralSecondPart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.GammaInductiveStep

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem main : GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → LocalZetaFunction.St_ball → LocalZetaFunction.St_ser → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → FirstRowIntegrandIntegrable → FirstRowRamifiedCharacter := by
  intro hlc _ _ _ _ hb _ _ h4 k _ _ v μ _ m χ₀ t R ht hR hmul hsm f hlv hf e
  have pr : ProperSpace (v.adicCompletion k) := (hlc k v).1
  haveI : SigmaFinite (muM μ m m) := by unfold muM; infer_instance
  have hq := GeneralLinearForms.Proofs₂.WhittakerRaysResidueCardinality.one_lt_q v
  have Bs := hb k
  obtain ⟨e₀, he₀⟩ := cut_lo Bs hq m hR
  obtain ⟨N, hN⟩ := big (v := v) hq R
  obtain ⟨t', t'0, hlv'⟩ := exists_lj_La_one hb (Nat.add_comm 1 m) ht hlv
  have hout : ∀ e₁ : ℤ, e₁ ∉ Finset.Icc (-(N : ℤ)) (e - e₀) → ¬ q v ^ (-e₁) ≤ R ∨ restrictToDetValuation (e - e₁) (TruncatedTraceCharacter₂ v m R) = 0 := by
    intro e₁ h
    rw [Finset.mem_Icc, not_and_or] at h
    rcases h with h | h
    · exact Or.inl (not_le.2 (hN e₁ (by omega)))
    · exact Or.inr (he₀ _ (by omega))
  have hG0 : ∀ e₁ : ℤ, e₁ ∉ Finset.Icc (-(N : ℤ)) (e - e₀) → ∀ p, GG v m R χ₀ f e e₁ p = 0 := by
    intro e₁ h p
    unfold GG
    rcases hout e₁ h with h | h
    · rw [aa0 Bs χ₀ h]; simp
    · unfold bb; rw [h]; simp
  have hsum : ∀ p, FirstRowUnfoldedIntegrand v m R f e p = ∑ e₁ ∈ Finset.Icc (-(N : ℤ)) (e - e₀), GG v m R χ₀ f e e₁ p := by
    intro p
    by_cases h0 : Valued.v p.1 = 0
    · rw [Finset.sum_eq_zero fun e₁ _ => F2 m R χ₀ f e e₁ p (by rw [h0]; exact (WithZero.exp_ne_zero).symm)]
      unfold FirstRowUnfoldedIntegrand
      rw [map_mul, h0, zero_mul, if_neg (WithZero.exp_ne_zero).symm]
    · have hs : Valued.v p.1 = WithZero.exp (-(-(WithZero.log (Valued.v p.1)))) := by rw [neg_neg, WithZero.exp_log h0]
      rw [F1 Bs hq m R hf e _ p hs]
      refine (Finset.sum_eq_single _ (fun e₁ _ hne => F2 m R χ₀ f e e₁ p fun h => hne ?_) (fun h => hG0 _ h p)).symm
      have := WithZero.exp_injective (h.symm.trans hs)
      omega
  have hint : ∀ e₁, Integrable (GG v m R χ₀ f e e₁) (μ.prod (muM μ m m)) := fun e₁ =>
    ((integrable_shellFactor hlc hb h4 μ ht hR hmul hsm e₁).mul_prod (h4 k v μ m t' R (e - e₁) _ t'0 hR hlv')).const_mul _
  have hI : ∀ e₁, ∫ p, GG v m R χ₀ f e e₁ p ∂(μ.prod (muM μ m m)) = (((q v ^ (-(e₁ : ℝ) * m / 2) : ℝ) : ℂ) *
        (if q v ^ (-e₁) ≤ R then ∫ x in {x : v.adicCompletion k | Valued.v x = WithZero.exp (-e₁)}, psi (ev v x) * e0 v χ₀ x ∂μ else 0)) *
      (((q v ^ (-((e - e₁ : ℤ) : ℝ) / 2) : ℝ) : ℂ) * LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation (e - e₁) (TruncatedTraceCharacter₂ v m R)) (NormalizedBlockRestriction v (Nat.add_comm 1 m) f 1) 1) := by
    intro e₁
    unfold GG
    rw [integral_const_mul, integral_prod_mul, aaI Bs]
    have : ∫ x, bb v m R f (e - e₁) x ∂muM μ m m = LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation (e - e₁) (TruncatedTraceCharacter₂ v m R)) (NormalizedBlockRestriction v (Nat.add_comm 1 m) f 1) 1 := by
      unfold bb LocalMatrixIntegral
      simp only [MonoidHom.id_apply, one_mul]
    rw [this]; ring
  simp only [hsum]
  rw [integral_finsetSum _ fun e₁ _ => hint e₁]
  simp only [← hI]
  refine (finsum_eq_sum_of_support_subset _ fun e₁ he₁ => ?_).symm
  by_contra h
  apply he₁
  simp only [hG0 e₁ (by simpa using h), integral_zero]

end GeneralLinearForms.Proofs₂.RowBlockIntegralSecondPart
