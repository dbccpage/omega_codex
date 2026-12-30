import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RankinSelberg.UnfoldingIntegrand

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerFourierIntegrand
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.WhittakerCoefficientIntegral

variable {k : Type} [Field k] [NumberField k] {m : ℕ} [AdeleTopologyProperties k]

theorem invQ_zero_Fq (hm : St_mat) (hp : St_psi) (hC : EisensteinSums.MirabolicCoefficientProperties) (c : k) (A Ξ : G k m → ℂ) (hA : IsUnipotentEquivariant₃ c A) (h1 : Continuous Ξ) (h2 : IsInvariantRationalUnipotentFromRow m Ξ) (p : ℕ) (hpm : p ≤ m) :
    IsInvariantRationalUnipotentFromRow 0 (StageIntegrand c A Ξ p) := by
  intro γ g hγ
  have hu : Uni γ := ((hm k m).z0 γ).1.2 hγ
  unfold StageIntegrand
  rw [invariant_rational_unipotent hm hp c A hA γ hu, (hC k m (-c) Ξ m h1 h2 p hpm).2.1 γ g (fun a b _ hba => hγ a b (Nat.zero_le _) hba)]

theorem invZ_succ_Fq (hp : St_psi) (hC : EisensteinSums.MirabolicCoefficientProperties) (c : k) (A Ξ : G k m → ℂ) (hA : IsUnipotentEquivariant₃ c A) (h1 : Continuous Ξ) (h2 : IsInvariantRationalUnipotentFromRow m Ξ) (p : ℕ) (hpm : p ≤ m) :
    IsInvariantUnipotentTrivialColumns (p + 1) (StageIntegrand c A Ξ p) := by
  intro y g hy
  have hψ := hp k
  unfold StageIntegrand
  rw [hA y g hy.1, (hC k m (-c) Ξ m h1 h2 p hpm).2.2.1 y g hy, superdiagSum_zero_eq hy]
  have e : psi (algebraMap k (Ad k) c * sup p y) * psi (algebraMap k (Ad k) (-c) * sup p y) = 1 := by
    rw [← hψ.1, map_neg, neg_mul, add_neg_cancel, psi_zero' hp]
  calc _ = (psi (algebraMap k (Ad k) c * sup p y) * psi (algebraMap k (Ad k) (-c) * sup p y)) *
        (A g * co (-c) p Ξ g) := by ring
    _ = _ := by rw [e, one_mul]

theorem avg_Fq_col_mul_eq_Fq_pred (hm : St_mat) (hp : St_psi) (h1 : MirabolicExpansion.St_co1) (c : k) (A Ξ : G k m → ℂ) (hA : IsUnipotentEquivariant₃ c A) {p : ℕ} (h0 : 0 < p) (hpm : p < m)
    (g : G k m) : avg (fun x : Fin p → Ad k => StageIntegrand c A Ξ p (col p x * g)) = StageIntegrand c A Ξ (p - 1) g := by
  have hM := hm (Ad k) m
  have e : ∀ x : Fin p → Ad k, StageIntegrand c A Ξ p (col p x * g) =
      A g * (co (-c) p Ξ (col p x * g) * conj (psi (algebraMap k (Ad k) (-c) * lastEntry x))) := by
    intro x
    have hz := (hM.col p x x).1
    unfold StageIntegrand
    rw [hA _ _ hz.1, (hM.col p x x).2.2 0, if_pos ⟨h0, hpm⟩, map_neg, neg_mul, psi_neg' hp, Complex.conj_conj]
    ring
  simp only [e]
  rw [avg_smul]
  unfold StageIntegrand
  rw [(h1 k m (-c)).step p Ξ h0 hpm]
  rfl

theorem main : ReductionTheory.ReductionTheoryDef3 → EisensteinSums.FourierCoefficientSlowlyIncreasing → AdelicAnalysis.St_cmp → AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef4 → MirabolicExpansion.St_co1 → ConverseTheoremPreliminaries.UnipotentCosetIntegralAveraging → GodementJacquet.St_ht → EisensteinSums.MirabolicCoefficientProperties → St_hNk → WhittakerProductIntegrable := by
  intro _ hcoM _ _ _ hp _ hm _ h1 hav hht hC hNk k _ _ _ m c A Ξ r hAm hA hMG hInv hf
  have hI := integrable_stageIntegrand hm hcoM hC hNk hht r c A Ξ hAm hMG hInv hf
  have key : ∀ p, p < m → ∫ g, StageIntegrand c A Ξ p g ∂qm k m 0 = ∫ g, StageIntegrand c A Ξ 0 g ∂qm k m 0 := by
    intro p
    induction p with
    | zero => intro _; rfl
    | succ p ih =>
      intro hp'
      rw [hav k m (p + 1) _ hp' (measurable_Fq hC c A Ξ hAm hMG.1 hInv _ hp'.le) (invQ_zero_Fq hm hp hC c A Ξ hA hMG.1 hInv _ hp'.le)
        (invZ_succ_Fq hp hC c A Ξ hA hMG.1 hInv _ hp'.le) (hI _ hp'.le)]
      simp only [avg_Fq_col_mul_eq_Fq_pred hm hp h1 c A Ξ hA (Nat.succ_pos p) hp']
      exact ih (by omega)
  have htop := (h1 k m (-c)).top (m - 1) Ξ (by omega)
  have i1 := hI (m - 1) (Nat.sub_le _ _)
  have i0 := hI 0 (Nat.zero_le _)
  unfold StageIntegrand at i1 i0
  simp only [htop] at i1
  refine ⟨i1, i0, ?_⟩
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · have := (h1 k m (-c)).top 0 Ξ (by omega)
    simp only [this]
  · have := key (m - 1) (by omega)
    simp only [StageIntegrand, htop] at this
    exact this

end GeneralLinearForms.Proofs₂.WhittakerFourierIntegrand
