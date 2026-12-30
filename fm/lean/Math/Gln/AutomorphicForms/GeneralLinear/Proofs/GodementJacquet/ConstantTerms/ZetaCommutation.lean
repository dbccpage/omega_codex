import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ConstantTerms.ConstantTermMap

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConstantTermTranslateSpan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {i l : ℕ}
variable {K : Type} [NormedField K] [MeasurableSpace K] (μ : Measure K) {m : ℕ}

theorem localGodementJacquetZeta_mul_left (j : GL (Fin m) K →* G k (i + l)) (Ψ : Mx m K → ℂ) (Φ : G k (i + l) → ℂ) (s : ℂ) (E : G k (i + l)) :
    LocalGodementJacquetZeta μ j Ψ (fun g => Φ (E * g)) s = fun g => LocalGodementJacquetZeta μ j Ψ Φ s (E * g) := by
  funext g; simp only [LocalGodementJacquetZeta, mul_assoc]

theorem invQ_localGodementJacquetZeta (j : GL (Fin m) K →* G k (i + l)) (Ψ : Mx m K → ℂ) {Φ : G k (i + l) → ℂ} (s : ℂ)
    (hΦ : IsInvariantRationalUnipotentFromRow (i + l) Φ) : IsInvariantRationalUnipotentFromRow (i + l) (LocalGodementJacquetZeta μ j Ψ Φ s) := by
  intro γ g hγ; simp only [LocalGodementJacquetZeta, mul_assoc, hΦ γ _ hγ]

theorem localGodementJacquetZeta_sum_smul (j : GL (Fin m) K →* G k (i + l)) (Ψ : Mx m K → ℂ) (s : ℂ) {r : ℕ}
    (hlin : ∀ Φ, HasModerateGrowthOfOrder r Φ → ∀ (c : ℂ) Φ', HasModerateGrowthOfOrder r Φ' → LocalGodementJacquetZeta μ j Ψ (c • Φ + Φ') s = c • LocalGodementJacquetZeta μ j Ψ Φ s + LocalGodementJacquetZeta μ j Ψ Φ' s)
    {ι : Type} (t : Finset ι) (c : ι → ℂ) (Y : ι → G k (i + l) → ℂ) (hY : ∀ q, HasModerateGrowthOfOrder r (Y q)) :
    LocalGodementJacquetZeta μ j Ψ (∑ q ∈ t, c q • Y q) s = ∑ q ∈ t, c q • LocalGodementJacquetZeta μ j Ψ (Y q) s := by
  classical
  induction t using Finset.induction_on with
  | empty => funext g; simp [LocalGodementJacquetZeta]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    exact hlin _ (hY a) _ _ ((mgS r).sum_mem fun q _ => (mgS r).smul_mem _ (hY q))

theorem localGodementJacquetZeta_aeval_lT (hH : AdelicHeightRules k (i + l)) (j : GL (Fin m) K →* G k (i + l)) (Ψ : Mx m K → ℂ) (s : ℂ) {r : ℕ}
    (hlin : ∀ Φ, HasModerateGrowthOfOrder r Φ → ∀ (c : ℂ) Φ', HasModerateGrowthOfOrder r Φ' → LocalGodementJacquetZeta μ j Ψ (c • Φ + Φ') s = c • LocalGodementJacquetZeta μ j Ψ Φ s + LocalGodementJacquetZeta μ j Ψ Φ' s)
    (D : G k (i + l)) (Q : Polynomial ℂ) {Y : G k (i + l) → ℂ} (hY : HasModerateGrowthOfOrder r Y) :
    LocalGodementJacquetZeta μ j Ψ (Polynomial.aeval (lT D) Q Y) s = Polynomial.aeval (lT D) Q (LocalGodementJacquetZeta μ j Ψ Y s) := by
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]
  rw [localGodementJacquetZeta_sum_smul μ j Ψ s hlin _ _ _ fun q => pow_mem' (lT D) (mgS r) (fun x hx => MG_left_translate hH D hx) q Y hY]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [lT_pow_apply, lT_pow_apply, localGodementJacquetZeta_mul_left]

theorem sum_eval (hct : ConstantTermModerateGrowth) (D : G k (i + l)) (Q : Polynomial ℂ) {ι : Type} [Fintype ι] (c : ι → ℂ)
    (Y : ι → G k (i + l) → ℂ) (hY : ∀ r, (∃ R, HasModerateGrowthOfOrder R (Y r)) ∧ IsInvariantRationalUnipotentFromRow (i + l) (Y r)) (g : G k (i + l)) :
    Polynomial.aeval (lT D) Q (ct i (∑ r, c r • Y r)) g = ∑ r, c r * Polynomial.aeval (lT D) Q (ct i (Y r)) g := by
  rw [ct_sum_smul hct _ c Y hY, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]

end
end GeneralLinearForms.GodementJacquet.ConstantTermTranslateSpan
