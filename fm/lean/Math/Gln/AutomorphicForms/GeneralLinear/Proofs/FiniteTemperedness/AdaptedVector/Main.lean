import Gln.AutomorphicForms.GeneralLinear.Proofs.FiniteTemperedness.AdaptedVector.SliceNormGrowth
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.LastRowFamilies
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LocalModels.Translation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteTemperedness_good
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction

open GeneralLinearForms.Proofs₂.TorusLaurentExpansion GeneralLinearForms.Proofs₂.FactorisationAtPlaces

variable {k : Type} [Field k] [NumberField k] {n m : ℕ} {v : Pl k}

theorem ord (hb : St_bas) {ϖ : (v.adicCompletion k)ˣ} (h : Unif v ϖ) (x : (v.adicCompletion k)ˣ) : ∃ j : ℤ, ‖(x / ϖ ^ j).val‖ = 1 ∧ ‖x.val‖ = q v ^ (-j) := by
  have h0 : Valued.v x.val ≠ 0 := (Valuation.ne_zero_iff _).2 x.ne_zero
  have := (((hb k).nrm v x.val).2.1 (-(Valued.v x.val).log)).1 (by rw [neg_neg, WithZero.exp_log h0])
  refine ⟨-(Valued.v x.val).log, ?_, this⟩
  have hq := q_gt v
  rw [Units.val_div_eq_div_val, norm_div, this, Units.val_zpow_eq_zpow_val, norm_zpow, nrm_unif hb v h, _root_.inv_zpow', div_self (by positivity)]

theorem bd_sq (σ : ℝ) (t : Fin m → (v.adicCompletion k)ˣ) (l : Fin m → ℤ) (h : ∀ i, ‖(t i).val‖ = q v ^ (-l i)) :
    bd 1 σ t ^ 2 = q v ^ (-(twoRhoPairing l : ℝ) - (∑ i, l i : ℤ) + 2 * σ * (∑ i, l i : ℤ)) := by
  have q0 : 0 < q v := by linarith [q_gt v]
  unfold bd
  simp only [h, ← Real.rpow_intCast, ← Real.rpow_mul q0.le]
  rw [← Real.rpow_sum_of_pos q0, ← Real.rpow_natCast, ← Real.rpow_mul q0.le]
  congr 1
  unfold twoRhoPairing
  push_cast
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem fin [AdeleTopologyProperties k] (B : St_base) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {t : v.adicCompletion k} (ht : t ≠ 0) {D : ℕ} {W : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (W2 : IsRightCongruenceInvariant t W) (W3 : Sp ϖ D W)
    (k₀ : ℤ) (N : ℕ) (C : ℝ) (hC : 0 ≤ C) (δ : ℝ) (hk : ∀ (l : Fin m → ℤ), ∀ κ ∈ KO v m, W (up m.le_succ (dg (fun a => ϖ ^ l a) * κ)) ≠ 0 → k₀ ≤ ∑ a, l a)
    (h : ∀ j : ℕ, (AdaptedFunctions.cf v ϖ W (fun h => conj (W (up m.le_succ h))) (k₀ + j)).re * (q v ^ (1 - 2 * δ)) ^ j ≤ C * ((j : ℝ) + 1) ^ N) (σ : ℝ) (hσ : δ < σ) :
    ∃ C : ℝ, ∀ t, ∀ κ ∈ KO v m, ‖W (up m.le_succ (dg t * κ))‖ ≤ C * bd 1 σ t := by
  have q1 := q_gt v
  have q0 : 0 < q v := by linarith
  obtain ⟨c, hc, hT⟩ := term B (ϖ := ϖ) ht W2 W3
  obtain ⟨C₂, hC₂, hp⟩ := exists_polynomial_le_const_mul_exponential N (Real.one_lt_rpow q1 (show 0 < 2 * (σ - δ) by linarith))
  refine ⟨√(C * C₂ / c * q v ^ ((k₀ : ℝ) - 2 * σ * k₀)), fun s κ hκ => ?_⟩
  choose l h1 h2 using fun i => ord B.bas hϖ (s i)
  have e : dg s * κ = dg (fun i => ϖ ^ l i) * (dg (fun i => s i / ϖ ^ l i) * κ) := by
    rw [← mul_assoc, ← (B.mat _ m).dg.1]; congr 2; funext i; simp
  have hκ' := mul_mem (diagonal_mem_maximalCompact B.cmp v _ h1) hκ
  have b0 : 0 ≤ bd 1 σ s := Finset.prod_nonneg fun i _ => by positivity
  rw [e]
  generalize dg (fun i => s i / ϖ ^ l i) * κ = x at hκ'
  by_cases h0 : W (up m.le_succ (dg (fun i => ϖ ^ l i) * x)) = 0
  · rw [h0, norm_zero]; positivity
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 (hk l x hκ' h0))
  have hj' : ∑ i, l i = k₀ + j := by omega
  refine le_of_sq_le_sq ?_ (by positivity) |> fun h => h
  rw [mul_pow, Real.sq_sqrt (by positivity), bd_sq σ s l h2, hj']
  have a1 := hT l x hκ'
  rw [hj'] at a1
  have a2 := (mul_le_mul_of_nonneg_right a1 (show 0 ≤ (q v ^ (1 - 2 * δ)) ^ j by positivity)).trans ((h j).trans (mul_le_mul_of_nonneg_left (hp j) hC))
  rw [← Real.rpow_intCast, ← Real.rpow_natCast (q v ^ _), ← Real.rpow_natCast (q v ^ _), ← Real.rpow_mul q0.le, ← Real.rpow_mul q0.le] at a2
  have a3 : q v ^ ((k₀ : ℝ) - 2 * σ * k₀) * q v ^ (-(twoRhoPairing l : ℝ) - (k₀ + j : ℤ) + 2 * σ * (k₀ + j : ℤ)) * (q v ^ (twoRhoPairing l : ℝ) * q v ^ ((1 - 2 * δ) * j)) = q v ^ (2 * (σ - δ) * j) := by
    simp only [← Real.rpow_add q0]; congr 1; push_cast; ring
  rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hc]
  refine le_of_mul_le_mul_right ?_ (show 0 < q v ^ (twoRhoPairing l : ℝ) * q v ^ ((1 - 2 * δ) * j) by positivity)
  rw [mul_assoc (C * C₂), a3]
  linarith

theorem vec [AdeleTopologyProperties k] (B : St_base) (h4 : MirabolicExpansion.CoefficientFourierRelation) (hfkl : LocalWhittakerFactorHasLevel) (hclA : ClassAdmissibility.ClassFiniteTranslateCombination) (hlev : LevelIffLocalLevel) (hL : RecurrencesAndSeparation.CoefficientTranslationLinearity) {f : Form k} {φ} (hCl : InCuspidalClass f φ) {w κ} (hF : WhittakerFactorsAtPlace₂ v 1 φ w κ)
    (μ : GL (Fin f.n) (v.adicCompletion k) →₀ ℂ) (h0 : act μ w ≠ 0) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) :
    ∃ t, LabelledPrincipalSeries.IsUniformiserAndLevel v ϖ t ∧ IsLocalWhittakerType v 1 (act μ w) ∧ IsRightCongruenceInvariant t (act μ w) ∧ act μ w ∈ LocalFunctionSpan v 1 f t := by
  have C := B.cmp k f.n
  have hF' : WhittakerFactorsAtPlace₂ v 1 (act (μ.mapDomain (finitePlaceEmbedding v)) φ) (act μ w) κ := ⟨fun g => by
    rw [hL k _ 1 0 _ φ hCl.1.cont, GeneralLinearForms.Proofs₂.GammaLocalModels.act_map]
    unfold act Finsupp.sum
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by beta_reduce; rw [hF.1, hF.2, map_mul, (C.jF v x).2.1, mul_assoc], hF.2⟩
  have hne : act (μ.mapDomain (finitePlaceEmbedding v)) φ ≠ 0 := fun e => by
    obtain ⟨g₀, hg⟩ := Function.ne_iff.1 (GeneralLinearForms.Proofs₂.TemperednessLocalFunctionalEquation.fourierCoeff_ne_zero_of_isCuspForm h4 B.cusp (one_ne_zero (α := k)) hCl.1)
    rw [hF.1] at hg
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    have := hF'.1 (g₀ * finitePlaceEmbedding v ((gv v g₀)⁻¹ * x))
    rw [hF.2, map_mul (gv v), (C.jF v _).2.1, mul_inv_cancel_left, e] at this
    have z := congrFun (hL k _ 1 0 0 φ hCl.1.cont) (g₀ * finitePlaceEmbedding v ((gv v g₀)⁻¹ * x))
    rw [show act 0 φ = 0 from rfl, this] at z
    exact mul_ne_zero hx (right_ne_zero_of_mul hg) z
  have hC' := hclA k f φ {v} _ hCl (fun y hy => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
    exact ⟨(C.jF v x).1, fun u hu => (C.jF v x).2.2 u (by simpa using hu)⟩) hne
  have hC'' := hC'
  obtain ⟨-, -, M, hMd, hM⟩ := hC''
  have n1 : ‖pv v M.val * ϖ.val‖ ≤ ‖pv v M.val‖ ∧ ‖pv v M.val * ϖ.val‖ < 1 := by
    have := inv_lt_one_of_one_lt₀ (q_gt v)
    have h2 : 0 ≤ (q v)⁻¹ := inv_nonneg.2 (by linarith [q_gt v])
    rw [norm_mul, nrm_unif B.bas v hϖ]
    constructor <;> nlinarith [hMd.2.1 v, norm_nonneg (pv v M.val)]
  exact ⟨pv v M.val * ϖ.val, ⟨hϖ, mul_ne_zero (GeneralLinearForms.Proofs₂.LocalZetaFourierTransformCutoff.idele_component_ne_zero_fourier M v) ϖ.ne_zero, n1.2⟩,
    (loc B h4 hfkl hC' one_ne_zero hF' fun x hx => (hlev k v _ M _).1 (lev_v hM) x ⟨hx.1, fun a b => (hx.2 a b).trans n1.1⟩).2⟩

theorem seed [AdeleTopologyProperties k] (B : St_base) (h4 : MirabolicExpansion.CoefficientFourierRelation) (hC : EisensteinSums.MirabolicCoefficientProperties) {φ : G k (m + 1) → ℂ} (h : IsCuspForm φ) : ∃ W : G k m → ℂ, Continuous W ∧ ConverseTheoremPreliminaries.IsUnipotentEquivariant₃ 1 W ∧ W 1 ≠ 0 := by
  obtain ⟨g₀, hg⟩ := Function.ne_iff.1 (GeneralLinearForms.Proofs₂.TemperednessLocalFunctionalEquation.fourierCoeff_ne_zero_of_isCuspForm h4 B.cusp (one_ne_zero (α := k)) h)
  obtain ⟨a, -, b, -⟩ := hC k (m + 1) 1 φ (m + 1) h.cont (fun γ g _ => h.inv γ g) 0 (Nat.zero_le _)
  refine ⟨fun x => co 1 0 φ (up m.le_succ x * g₀), a.comp ((GeneralLinearForms.Proofs₂.LastRowFamilies.cont_up _).mul continuous_const), fun y g hy => ?_, by simpa using hg⟩
  beta_reduce
  rw [map_mul, mul_assoc, b _ _ (((B.mat _ _).z0 _).2.2.1.1 (uni_up B hy).1), (uni_up B hy).2]

theorem main : ConverseTheoremPreliminaries.St_base → MirabolicExpansion.CoefficientFourierRelation → GammaMultiplicativity.LocalWhittakerFactorHasLevel → GammaMultiplicativity.GlobalIntegralFactorisation₂ → ConverseTheoremPreliminaries.WhittakerReplacementInIntegral → ClassAdmissibility.St_eM → ClassAdmissibility.ClassFiniteTranslateCombination → LocalZetaFunction.LevelIffLocalLevel → SymmetricFunctions.LocalIwasawaDecomposition₃ → RecurrencesAndSeparation.CoefficientTranslationLinearity → EisensteinSums.MirabolicCoefficientProperties → GammaMultiplicativity.UniformWhittakerSupportBound → PoincareParseval.AllPlaceFactorProperties → PoincareParseval.FinitePlaceFactorExists → PoincareParseval.UnipotentQuotientFiniteMeasure → PoincareParseval.TensorProductAdapted → PoincareParseval.St_cut → PoincareParseval.AdaptedWeightedL2Inequality → PoincareParseval.ExistsDataOffFiniteSet → PoincareParseval.St_b1 → FiniteTemperedness.LevelVectorSumOfSimpleVectors → FiniteTemperedness.LocalFunctionalEquationTempered → FiniteTemperedness.St_42 → FiniteTemperedness.St_good := by
  intro B h4 hfkl hP hwh heM hclA hlev hi hL hC hU hpc hpcF hn hten hcut hPP hda hb1 hssm hlfe h42
  intro k _ _ _ v m φ₀ hφ φ w κ μ hm hW hRb hFl hT hCl hF hCN σ hσ
  by_cases h0 : ∀ h, act μ w (up m.le_succ h) = 0
  · exact ⟨0, fun t κ _ => by rw [h0]; simp⟩
  push Not at h0
  obtain ⟨h₀, h0⟩ := h0
  obtain ⟨ϖ, hϖ⟩ := GeneralLinearForms.Proofs₂.SatakeParameterUniqueness₂.exUnif v
  obtain ⟨t, hl, W1, W2, W4⟩ := vec B h4 hfkl hclA hlev hL hCl hF μ (fun e => h0 (congrFun e _)) hϖ
  obtain ⟨D, W3⟩ := sp B hU hϖ hl.2.1 W1 W2
  obtain ⟨k₀, N, C, H⟩ := h42 k v m hm ϖ t hl
  obtain ⟨H1, H2⟩ := H φ₀ hφ _ W4
  obtain ⟨Δ, hΔ, u0, u1, u2, hT'⟩ := hda k m {v} hFl
  obtain ⟨W₀, s1, s2, s3⟩ := seed B h4 hC hφ
  obtain ⟨b, hb, b1⟩ := hb1 k m Δ W₀ hΔ s1 s2 s3
  obtain ⟨C', hC', hg⟩ := grow B h4 hfkl hP hwh heM hclA hlev hssm hi hpc hpcF hn hten hcut hPP hm hl W1 W2 W3 Δ hΔ (by simpa using u0) (by simpa using u1) (by simpa using u2) hb b1 k₀ N C (zero_le_one.trans (q_gt v).le)
    (fun φ' hφ' c1 c2 ψ w' κ' c3 c4 => hlfe k v m hm ϖ φ₀ hφ φ' hφ' φ ψ w κ w' κ' μ hϖ hW hRb hT (hT' ⟨m, hm, φ', hφ'⟩ rfl c1 c2) hCl c3 hF c4 hCN) H2 h0
  exact fin B hϖ hl.2.1 W2 W3 k₀ (2 * N) C' hC' 0 H1 (by simpa using hg) σ hσ

end GeneralLinearForms.Proofs₂.FiniteTemperedness_good
