import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GlobalZetaIntegrals.SphericalRelation
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SatakeParameters.Uniqueness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaIntegralRelation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.ZetaIntegralOneSide

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem apply_localDiagonal_mul_eq_const_mul (hc : St_cmp) (hm : St_mat) (v : Pl k) (B : G k n → ℂ) (hZ : ∀ y g, Uni y → B (finitePlaceEmbedding v y * g) = B g)
    (t : Fin n → (v.adicCompletion k)ˣ) (cB : ℂ)
    (h1 : ∀ h0, gv v h0 = 1 → ∀ κ ∈ KO v n, B (h0 * finitePlaceEmbedding v (dg t * κ)) = cB * B h0 ∧ B (h0 * finitePlaceEmbedding v κ) = B h0)
    (h : G k n) (hh : NK v h) : B (finitePlaceEmbedding v (dg t) * h) = cB * B h := by
  obtain ⟨y, hy, hκ⟩ := hh
  obtain ⟨h0, g0, e0⟩ := split1 hc v h
  have cm := comm1 hc v h0 g0
  have A := hm (v.adicCompletion k) n
  have e1 : h = finitePlaceEmbedding v y⁻¹ * (h0 * finitePlaceEmbedding v (y * gv v h)) := by
    rw [← mul_assoc, cm, mul_assoc, ← map_mul, inv_mul_cancel_left]; exact e0
  have e2 : finitePlaceEmbedding v (dg t) * h = finitePlaceEmbedding v (dg t * y⁻¹ * (dg t)⁻¹) * (h0 * finitePlaceEmbedding v (dg t * (y * gv v h))) := by
    rw [← mul_assoc, cm, mul_assoc, ← map_mul]
    conv_lhs => rw [e0, ← mul_assoc, cm, mul_assoc, ← map_mul]
    congr 2
    group
  rw [e2, hZ _ _ (GeneralLinearForms.Proofs₂.EulerProductOnePlace.uni_cj' A t (GeneralLinearForms.Proofs₂.EulerProductOnePlace.uni_inv A hy)), (h1 h0 g0 _ hκ).1]
  conv_rhs => rw [e1, hZ _ _ (GeneralLinearForms.Proofs₂.EulerProductOnePlace.uni_inv A hy), (h1 h0 g0 _ hκ).2]

theorem exp_loc (hB : St_base) (s : ℂ) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (l : Fin m → ℤ) (d : ℝ) (hd : d = 1 / 2) :
    exp ((s - 1 / 2) * lnd (finitePlaceEmbedding v (dg fun j => ϖ ^ l j) : G k m)) = (((q v ^ d : ℝ) : ℂ) * qs v s) ^ (∑ j, l j) := by
  have hq := q_pos hB.bas v ϖ hϖ
  have h1 := nd hB.bas v ϖ hϖ l 1 (one_mem _)
  rw [mul_one] at h1
  rw [GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds.logDet_localEmbed hB.cmp hB.ln, h1, Real.log_zpow]
  have h3 := GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.exp_mul_log_eq_zpow_mul_exp (q v) hq d hd s (∑ j, l j) 0
  unfold qs
  rw [← mul_one ((((q v ^ d : ℝ) : ℂ) * (q v : ℂ) ^ (-s)) ^ (∑ j, l j))]
  convert h3 using 2
  · push_cast; ring
  · simp

theorem main : ConverseTheoremPreliminaries.St_base → SymmetricFunctions.LocalIwasawaDecomposition₃ → SymmetricFunctions.St_cos → EisensteinSums.MirabolicCoefficientProperties → EisensteinSums.WhittakerFactorisationAtPlace → EisensteinSums.FourierCoefficientKeepsSatake → RankinSelbergIntegrals.PairLocalPieriSeries → GammaMultiplicativity.St_side → SphericalWhittakerFactorisation → RankinSelbergUnramifiedComputation := by
  intro hB hi _ hC hfac h5 hloc _ _ k _ _ _ m c S a sh v hm0 hc1 hU hs hv qv nz u hu b sb b0
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.SatakeParameterUniqueness₂.exUnif u
  have hc2 : -c = 1 ∨ -c = -1 := by rcases hc1 with rfl | rfl <;> simp
  obtain ⟨sΦ, pΦ, oΦ, rΦ⟩ := shRel hB c hc1 S a sh hU hs u hu ϖ hϖ
  obtain ⟨sΞ, pΞ, rΞ⟩ := coRel hB.cmp hB.mat hB.dif hfac h5 hC hi ((-c : ℤ) : k) S (unramified_sign_of_unramified_one hU hc2) u hu ϖ hϖ b b0 v hv qv sb
  have hq := q_pos hB.bas u ϖ hϖ
  have hm := hB.mat
  have C := hB.cmp k m
  obtain ⟨d, hd', hd⟩ : ∃ d : ℝ, d = (((m + 1 : ℕ) : ℝ) - m) / 2 ∧ d = 1 / 2 := ⟨_, rfl, by push_cast; ring⟩
  refine ⟨ϖ, fun l => sΦ (padWithZeros (m + 1) l) / (√(q u) : ℂ) ^ twoRhoPairing (padWithZeros (m + 1) l) * (sΞ l / (√(q u) : ℂ) ^ twoRhoPairing l), hϖ,
    fun g l hg => apply_localDiagonal_mul_eq_const_mul hB.cmp hm u (fun h => sh (up m.le_succ h) * co ((-c : ℤ) : k) 0 v h) (fun y g hy => ?_) _ _
      (fun h0 e0 κ hκ => ?_) g hg, fun s L hL => ?_⟩
  · have hy' : Uni (finitePlaceEmbedding u y : G k m) := GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.unipotent_localEmbed u _ hy
    have hy2 : Uni (up m.le_succ y) := ((hm _ (m + 1)).up m m.le_succ y).2.2.1 1 (((hm _ m).z0 y).2.2.1.mp hy) |>.1
    have C' := hB.cmp k (m + 1)
    show sh (up m.le_succ (finitePlaceEmbedding u y * g)) * co ((-c : ℤ) : k) 0 v (finitePlaceEmbedding u y * g) = sh (up m.le_succ g) * co ((-c : ℤ) : k) 0 v g
    rw [map_mul, co_NE hm hC _ v hv qv _ g hy', blockEmbedding_localEmbedding_comm,
      hs.typ _ _ (GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.unipotent_localEmbed u _ hy2) (C'.jF u _).1 (fun w hw => (C'.jF u _).2.2 w fun e => hu (e ▸ hw)), ← blockEmbedding_localEmbedding_comm,
      ((hm _ (m + 1)).up m m.le_succ (finitePlaceEmbedding u y : G k m)).2.2.2.1 0, Int.cast_neg]
    linear_combination (sh (up m.le_succ g) * co (-(c : k)) 0 v g) * psi_cancel hB.psi (c : k) (sup 0 (finitePlaceEmbedding u y : G k m))
  · have u0 : gv u (up m.le_succ h0) = 1 := by rw [localComponent_upperBlock_eq hm, e0, map_one]
    have uk := GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃.blockEmbed_mem_maximalCompact u κ hκ
    constructor
    · show sh (up m.le_succ _) * _ = _ * (sh (up m.le_succ h0) * _)
      rw [map_mul, blockEmbedding_localEmbedding_comm, map_mul, GeneralLinearForms.Proofs₂.RankinSelbergPairLocalFactors.upperBlock_diagonalGL_zpow, (rΦ _ u0 _ uk (padWithZeros (m + 1) l)).1, (rΞ h0 e0 κ hκ l).1]
      ring
    · show sh (up m.le_succ _) * _ = sh (up m.le_succ h0) * _
      rw [map_mul, blockEmbedding_localEmbedding_comm, (rΦ _ u0 _ uk 0).2, (rΞ h0 e0 κ hκ 0).2]
  · have := hloc m (m + 1) (a u) b sΦ sΞ (q u) 1 (qs u s) L hm0 m.le_succ hq pΦ (pΞ nz).1 oΦ (pΞ nz).2 ?_
    · rwa [one_mul] at this
    rw [← hd']
    convert hL using 2 with l
    rw [if_pos (Or.inr (Nat.lt_succ_self m)), exp_loc hB s u ϖ hϖ l d hd, _root_.one_zpow]
    ring

end GeneralLinearForms.Proofs₂.LocalZetaIntegralRelation
