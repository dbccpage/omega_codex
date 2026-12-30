import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.PartialLFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.ResidueCardinalityPowers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductPositiveCoefficients
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.ResidueCardinalityPowerLemmas

variable {k : Type} [Field k] [NumberField k]

def ff (S : Finset (Pl k)) (a : Sys k) (p : PlaceExponentPair k) : ℝ :=
  if p.1 ∈ S then 0 else ‖((a p.1).map (· ^ (p.2 : ℕ))).sum‖ ^ 2 / (p.2 : ℕ)

theorem zero_le_ff (S : Finset (Pl k)) (a : Sys k) (p : PlaceExponentPair k) : 0 ≤ ff S a p := by
  unfold ff; split_ifs
  · exact le_rfl
  · positivity

theorem powerSum_tensor_conj (hps : EulerProductPoles.St_ps) (a : Sys k) (p : PlaceExponentPair k) : ps 1 (fun v => ten (a v) (cj a v)) p =
    ((‖((a p.1).map (· ^ (p.2 : ℕ))).sum‖ ^ 2 : ℝ) : ℂ) := by
  unfold ps
  rw [one_mul, hps.powerSumTensor]
  have : ((cj a p.1).map (· ^ (p.2 : ℕ))).sum = conj ((a p.1).map (· ^ (p.2 : ℕ))).sum := by
    rw [map_multiset_sum, cj, Multiset.map_map, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro z _
    simp
  rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem logTerm_tensor_conj_eq (h1 : NumberFieldPlaces.St_q1) (hps : EulerProductPoles.St_ps) (S : Finset (Pl k)) (a : Sys k) (x : ℝ) (p : PlaceExponentPair k) :
    ls S (fun v => ten (a v) (cj a v)) x p = ((ff S a p * Qp p ^ (-x) : ℝ) : ℂ) := by
  unfold ls ff
  split_ifs
  · simp
  · rw [powerSum_tensor_conj hps, residueCardPow_cpow_neg_ofReal h1]; push_cast; ring

theorem norm_logTerm_tensor_conj (h1 : NumberFieldPlaces.St_q1) (hps : EulerProductPoles.St_ps) (S : Finset (Pl k)) (a : Sys k) (x : ℝ) (p : PlaceExponentPair k) :
    ‖ls S (fun v => ten (a v) (cj a v)) x p‖ = ff S a p * Qp p ^ (-x) := by
  rw [logTerm_tensor_conj_eq h1 hps, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (zero_le_ff S a p) (Real.rpow_nonneg (residueCardPow_pos h1 p).le _))]

theorem bd (h1 : NumberFieldPlaces.St_q1) (hps : EulerProductPoles.St_ps) (S : Finset (Pl k)) (a : Sys k) (n : ℕ) (c : ℝ)
    (h : ∀ v ∉ S, (a v).card ≤ n ∧ ∀ z ∈ a v, ‖z‖ ≤ q v ^ c) :
    ∀ v ∉ S, (ten (a v) (cj a v)).card ≤ n * n ∧ ∀ z ∈ ten (a v) (cj a v), ‖z‖ ≤ q v ^ (2 * c) := by
  intro v hv
  obtain ⟨hc, hz⟩ := h v hv
  refine ⟨?_, ?_⟩
  · rw [hps.tensor_card]
    have : (cj a v).card = (a v).card := by simp [cj]
    rw [this]; exact Nat.mul_le_mul hc hc
  · intro z hz'
    unfold ten at hz'
    rw [Multiset.mem_bind] at hz'
    obtain ⟨u, hu, hz'⟩ := hz'
    rw [Multiset.mem_map] at hz'
    obtain ⟨w, hw, rfl⟩ := hz'
    unfold cj at hw
    rw [Multiset.mem_map] at hw
    obtain ⟨w', hw', rfl⟩ := hw
    rw [norm_mul, RCLike.norm_conj, two_mul, Real.rpow_add (q_pos h1 v)]
    exact mul_le_mul (hz u hu) (hz w' hw') (norm_nonneg _) (Real.rpow_nonneg (q_pos h1 v).le _)

theorem main : NumberFieldPlaces.St_q1 → EulerProductPoles.St_ps → St_log → LandauLemmaExponential → St_pos1 := by
  intro h1 hps hlog hlexp k _ _ S a n c σ σ₀ g hb hg hprod x hx
  obtain ⟨hl1, hl2⟩ := hlog k S (fun v => ten (a v) (cj a v))
  have hsm : ∀ y : ℝ, 2 * c + 1 < y → Summable fun p => ‖ls S (fun v => ten (a v) (cj a v)) y p‖ :=
    fun y hy => hl1 (n * n) (2 * c) y (bd h1 hps S a n c hb) hy
  have key := hlexp (PlaceExponentPair k) Qp (ff S a) g σ (one_lt_primePowerNorm h1) (zero_le_ff S a) hg (by
    filter_upwards [eventually_gt_atTop σ₀, eventually_gt_atTop (2 * c + 2)] with y hy1 hy2
    have hs := hsm y (by linarith)
    simp only [norm_logTerm_tensor_conj h1 hps] at hs
    refine ⟨hs, ?_⟩
    have hp := (hl2 (2 * c + 2) (hsm _ (by linarith))).2.2 (y : ℂ) (by simpa using hy2)
    rw [(hprod y hy1).unique hp]
    simp only [logTerm_tensor_conj_eq h1 hps]
    rw [← Complex.ofReal_tsum, Complex.ofReal_exp])
  simp only [norm_logTerm_tensor_conj h1 hps]
  exact key x hx

end GeneralLinearForms.Proofs₂.EulerProductPositiveCoefficients
