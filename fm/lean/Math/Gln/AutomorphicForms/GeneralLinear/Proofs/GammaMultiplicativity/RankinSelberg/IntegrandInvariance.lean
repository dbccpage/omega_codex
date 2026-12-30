import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RankinSelberg.SphericalCoefficients

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralOneSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

def RankinSelbergIntegrand [AdeleTopologyProperties k] (c : k) (Φ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ) (χ : (Ad k)ˣ →* ℂ) (s : ℂ) : G k m → ℂ :=
  fun h => wH c Φ h * co (-c) 0 Ξ h * ph χ s h

theorem q_pos (hb : St_bas) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) : 0 < q v := by
  have hn : ‖ϖ.val‖ = q v ^ (-1 : ℤ) := (((hb k).nrm v ϖ.val).2.1 1).1 hϖ
  have h0 : (0 : ℝ) ≤ q v := by unfold q; exact Nat.cast_nonneg _
  refine lt_of_le_of_ne h0 fun e => ?_
  rw [← e] at hn
  simp at hn

theorem prod_zpow_eq_zpow_sum₂₂ {K : Type} [Field K] (a : K) (ha : a ≠ 0) {ι : Type} (s : Finset ι) (l : ι → ℤ) : ∏ j ∈ s, a ^ l j = a ^ ∑ j ∈ s, l j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add₀ ha, ih]

theorem nd (hb : St_bas) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (l : Fin m → ℤ) (κ) (hκ : κ ∈ KO v m) :
    ‖((dg fun j => ϖ ^ l j) * κ : GL (Fin m) (v.adicCompletion k)).val.det‖ = q v ^ (-(∑ j, l j)) := by
  have hn : ‖ϖ.val‖ = q v ^ (-1 : ℤ) := (((hb k).nrm v ϖ.val).2.1 1).1 hϖ
  have : (dg fun j => ϖ ^ l j : GL (Fin m) (v.adicCompletion k)).val.det = ∏ j, ϖ.val ^ l j := by
    show (diagonal fun i => ((ϖ ^ l i : (v.adicCompletion k)ˣ) : v.adicCompletion k)).det = _
    rw [det_diagonal]; simp
  rw [Units.val_mul, det_mul, norm_mul, norm_det_integralGL₂ (hb k) v κ hκ, mul_one, this, prod_zpow_eq_zpow_sum₂₂ _ ϖ.ne_zero, norm_zpow, hn, ← _root_.zpow_mul]
  congr 1; ring

theorem detFactor_localEmbedding_diagonal (hb : St_bas) (hc : St_cmp) (hm : St_mat) (hl : AllIdeleLogNormProperties) (χ : (Ad k)ˣ →* ℂ) (s : ℂ) (v : Pl k) (e : ℂ) (he : IsUnramifiedWithValueAt χ v e)
    (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (l : Fin m → ℤ) (κ) (hκ : κ ∈ KO v m) (d : ℝ) (hd : d = 1 / 2) :
    ph χ s (finitePlaceEmbedding v ((dg fun j => ϖ ^ l j) * κ) : G k m) = e ^ (∑ j, l j) * (((q v ^ d : ℝ) : ℂ) * qs v s) ^ (∑ j, l j) := by
  have hq := q_pos hb v ϖ hϖ
  have h1 := nd hb v ϖ hϖ l κ hκ
  unfold ph
  rw [← localCharacter_det hb hc hm, GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.logDet_localEmbed hc hl, h1, Real.log_zpow]
  have h2 := he (GeneralLinearGroup.det ((dg fun j => ϖ ^ l j) * κ)) (∑ j, l j) ((((hb k).nrm v _).2.1 _).2 h1)
  have h3 := GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.exp_mul_log_eq_zpow_mul_exp (q v) hq d hd s (∑ j, l j) 0
  unfold cu qs
  rw [h2]
  congr 1
  rw [← mul_one ((((q v ^ d : ℝ) : ℂ) * (q v : ℂ) ^ (-s)) ^ (∑ j, l j))]
  convert h3 using 2
  · push_cast; ring
  · simp

theorem NE_wH_of_continuous_of_invQ [AdeleTopologyProperties k] (hm : St_mat) (hC : EisensteinSums.MirabolicCoefficientProperties) (c : k) (Φ : G k (m + 1) → ℂ) (h1 : Continuous Φ) (h2 : IsInvariantRationalUnipotentFromRow (m + 1) Φ) : IsUnipotentEquivariant₃ c (wH c Φ) := by
  intro y g hy
  unfold wH
  rw [map_mul, (hC k (m + 1) c Φ (m + 1) h1 h2 0 (Nat.zero_le _)).2.2.1 _ _ (((hm _ (m + 1)).up m m.le_succ y).2.2.1 1 (((hm _ m).z0 y).2.2.1.mp hy)),
    ((hm _ (m + 1)).up m m.le_succ y).2.2.2.1 0]

theorem co_NE [AdeleTopologyProperties k] (hm : St_mat) (hC : EisensteinSums.MirabolicCoefficientProperties) (c : k) (Ξ : G k m → ℂ) (h1 : Continuous Ξ) (h2 : IsInvariantRationalUnipotentFromRow m Ξ) : IsUnipotentEquivariant₃ c (co c 0 Ξ) :=
  fun y g hy => (hC k m c Ξ m h1 h2 0 (Nat.zero_le _)).2.2.1 _ _ (((hm _ m).z0 y).2.2.1.mp hy)

theorem invZ_zero_FF [AdeleTopologyProperties k] (ho : ReductionTheoryDef3) (hm : St_mat) (hl : AllIdeleLogNormProperties) (hp : St_psi) (hC : EisensteinSums.MirabolicCoefficientProperties) (c : k) (Φ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ)
    {χ : (Ad k)ˣ →* ℂ} (hχ : IsChar χ) (s : ℂ) (h1 : Continuous Φ) (h2 : IsInvariantRationalUnipotentFromRow (m + 1) Φ) (h3 : Continuous Ξ) (h4 : IsInvariantRationalUnipotentFromRow m Ξ) :
    IsInvariantUnipotentTrivialColumns 0 (RankinSelbergIntegrand c Φ Ξ χ s) := by
  intro y g hy
  have hy' : Uni y := (((hm _ m).z0 y).2.1).2 hy
  have M := multiplicative_ph (m := m) ho hm hl hχ s
  unfold RankinSelbergIntegrand
  rw [NE_wH_of_continuous_of_invQ hm hC c Φ h1 h2 y g hy', co_NE hm hC (-c) Ξ h3 h4 y g hy', M.mul, M.uni y hy', one_mul]
  linear_combination (wH c Φ g * co (-c) 0 Ξ g * ph χ s g) * psi_cancel hp c (sup 0 y)

end GeneralLinearForms.Proofs₂.ZetaIntegralOneSide
