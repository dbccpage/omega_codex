import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.RankinSelberg.IntegrandInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralOneSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem blockEmbedding_localEmbedding_comm (v : Pl k) (x : GL (Fin m) (v.adicCompletion k)) : up m.le_succ (finitePlaceEmbedding v x : G k m) = finitePlaceEmbedding v (up m.le_succ x) :=
  GeneralLinearForms.Proofs₂.RankinSelbergPairLocalFactors.up_emb m.le_succ _ x

theorem localComponent_upperBlock_eq (hm : St_mat) (v : Pl k) (h : G k m) : gv v (up m.le_succ h) = up m.le_succ (gv v h) :=
  ((hm (Ad k) (m + 1)).map _ (pv v)).2.1 m m.le_succ h

theorem FF_unramified_factor_mul_eulerFactor [AdeleTopologyProperties k] (ho : ReductionTheoryDef3) (hb : St_bas) (hc : St_cmp) (hm : St_mat) (hl : AllIdeleLogNormProperties) (hp : St_psi) (hd : St_dif) (hfac : EisensteinSums.WhittakerFactorisationAtPlace)
    (h5 : EisensteinSums.FourierCoefficientKeepsSatake) (hC : EisensteinSums.MirabolicCoefficientProperties) (hi : LocalIwasawaDecomposition₃) (hloc : PairLocalPieriSeries) (hm0 : 0 < m) (c : k) (T : Finset (Pl k)) (hU : IsUnramifiedCharacterOff c (T : Set (Pl k)))
    (Φ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ) {χ : (Ad k)ˣ →* ℂ} (hχ : IsChar χ) (s : ℂ) (hΦ : Continuous Φ) (qΦ : IsInvariantRationalUnipotentFromRow (m + 1) Φ)
    (hΞ : Continuous Ξ) (qΞ : IsInvariantRationalUnipotentFromRow m Ξ) (v : Pl k) (hv : v ∉ T) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (a b : Multiset ℂ) (e : ℂ)
    (sa : Sat v Φ a) (sb : Sat v Ξ b) (a0 : (0 : ℂ) ∉ a) (b0 : (0 : ℂ) ∉ b) (he : IsUnramifiedWithValueAt χ v e)
    (nzΦ : ∃ g, co c 0 Φ g ≠ 0) (nzΞ : ∃ g, co (-c) 0 Ξ g ≠ 0) :
    ∃ c' : (Fin m → ℤ) → ℂ, (∀ g (l : Fin m → ℤ), NK v g → RankinSelbergIntegrand c Φ Ξ χ s (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) * g) = c' l * RankinSelbergIntegrand c Φ Ξ χ s g) ∧
      ∀ L, HasSum (fun l => c' l * (q v : ℂ) ^ twoRhoPairing l) L → L * eulerFactorPolynomial (ten a b) (e * qs v s) = 1 := by
  obtain ⟨sΦ, pΦ, rΦ⟩ := coRel hc hm hd hfac h5 hC hi c T hU v hv ϖ hϖ a a0 Φ hΦ qΦ sa
  obtain ⟨sΞ, pΞ, rΞ⟩ := coRel hc hm hd hfac h5 hC hi (-c) T (unramified_neg₂ hU) v hv ϖ hϖ b b0 Ξ hΞ qΞ sb
  have M := multiplicative_ph (m := m) ho hm hl hχ s
  have hq := q_pos hb v ϖ hϖ
  obtain ⟨d, hd', hd⟩ : ∃ d : ℝ, d = (((m + 1 : ℕ) : ℝ) - m) / 2 ∧ d = 1 / 2 := ⟨_, rfl, by push_cast; ring⟩
  refine ⟨fun l => sΦ (padWithZeros (m + 1) l) / (√(q v) : ℂ) ^ twoRhoPairing (padWithZeros (m + 1) l) * (sΞ l / (√(q v) : ℂ) ^ twoRhoPairing l) * e ^ (∑ j, l j) *
    (((q v ^ d : ℝ) : ℂ) * qs v s) ^ (∑ j, l j), fun g l hg => diagonal_mul_eigen_of_unipotentCompact hc hm v _ (invZ_zero_FF ho hm hl hp hC c Φ Ξ hχ s hΦ qΦ hΞ qΞ) _ _
      (fun h0 e0 κ hκ => ?_) g hg, fun L hL => ?_⟩
  · have u0 : gv v (up m.le_succ h0) = 1 := by rw [localComponent_upperBlock_eq hm, e0, map_one]
    have uk := GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.blockEmbed_mem_maximalCompact v κ hκ
    constructor
    · unfold RankinSelbergIntegrand wH
      rw [map_mul, blockEmbedding_localEmbedding_comm, map_mul, GeneralLinearForms.Proofs₂.RankinSelbergPairLocalFactors.upperBlock_diagonalGL_zpow, (rΦ _ u0 _ uk (padWithZeros (m + 1) l)).1, (rΞ h0 e0 κ hκ l).1, M.mul,
        detFactor_localEmbedding_diagonal hb hc hm hl χ s v e he ϖ hϖ l κ hκ d hd]
      ring
    · have h1 := detFactor_localEmbedding_diagonal hb hc hm hl χ s v e he ϖ hϖ 0 κ hκ d hd
      simp only [Pi.zero_apply, zpow_zero, GeneralLinearForms.Proofs₂.EisensteinShintaniFormula.diagonal_const_one, one_mul, Finset.sum_const_zero] at h1
      unfold RankinSelbergIntegrand wH
      rw [map_mul, blockEmbedding_localEmbedding_comm, (rΦ _ u0 _ uk 0).2, (rΞ h0 e0 κ hκ 0).2, M.mul, h1, mul_one]
  · refine hloc m (m + 1) a b sΦ sΞ (q v) e (qs v s) L hm0 m.le_succ hq (pΦ nzΦ).1 (pΞ nzΞ).1 (pΦ nzΦ).2 (pΞ nzΞ).2 ?_
    rw [← hd']
    convert hL using 2 with l
    rw [if_pos (Or.inr (Nat.lt_succ_self m))]
    ring

end GeneralLinearForms.Proofs₂.ZetaIntegralOneSide
