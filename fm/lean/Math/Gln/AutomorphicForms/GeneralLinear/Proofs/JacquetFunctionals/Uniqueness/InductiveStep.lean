import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.PowerMultiplication

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetUniquenessInductiveStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma realDegree_pos₈ (𝕜 : Type) [RCLike 𝕜] : 0 < (dd 𝕜 : ℝ) := by
  have : 0 < Module.finrank ℝ 𝕜 := Module.finrank_pos
  exact_mod_cast this

lemma cc_ne (v : 𝕜) (hv : v ≠ 0) : cc v ≠ 0 := by
  intro h1
  unfold cc at h1
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp at hre him
  exact hv (RCLike.ext (by simpa using hre) (by simpa using him))

lemma normWeight_ge_one (x : Fin n → 𝕜) : 1 ≤ nx x := by
  unfold nx
  have : 0 ≤ ∑ i, ‖x i‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  linarith

lemma bump_ex [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] : ∃ b : (Fin n → 𝕜) → ℂ, IsSmoothCompactlySupported b ∧ ∫ x, b x ∂(Measure.pi fun _ => μ) = 1 := by
  let φ : ContDiffBump (0 : Fin n → 𝕜) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨fun x => ((φ.normed (Measure.pi fun _ => μ) x : ℝ) : ℂ), ⟨Complex.ofRealCLM.contDiff.comp φ.contDiff_normed, ?_⟩, ?_⟩
  · exact (φ.hasCompactSupport_normed (μ := Measure.pi fun _ => μ)).comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  · show ∫ x, ((φ.normed (Measure.pi fun _ => μ) x : ℝ) : ℂ) ∂(Measure.pi fun _ => μ) = 1
    rw [integral_complex_ofReal, φ.integral_normed]; simp

theorem main : SmoothNormPolynomialGrowth → ExponentListShiftRules → St_alg → LoweringOperatorIterate → St_res → RestrictionDecayBound → JacquetFunctionalDecay → ArchimedeanWhittaker.St_lam → JacquetFunctionalRankRecursion → St_u1 → MultiplicationByCoordinatePower → St_u3 → St_u4 → St_u5 := by
  intro hk3 hlst halg hsit hres hresb hJb hlam hlamX hu1 hu1b hu3 hu4 𝕜 _ _ _ μ n c hSD hc hU L l hC hT
  haveI := hSD.1
  obtain ⟨b, hb, hb1⟩ := bump_ex (n := n) μ
  have hγ : c0 c ≠ 0 := by
    unfold c0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) (cc_ne c hc)
  obtain ⟨ι, _, w, k, p, hS⟩ := halg 𝕜 n (c0 c) hγ
  have hln := hlam 𝕜 μ n c hSD hc
  have hX := hlamX 𝕜 μ n c ι w k p hSD hc hS hln (hlam 𝕜 μ (n + 1) c hSD hc)
  obtain ⟨N, K, h3⟩ := hu3 𝕜 μ n c L l b hSD hC hT hb hb1
  obtain ⟨l₀, h40, h4C, h4T⟩ := hu4 𝕜 μ n c L l b hSD hC hT hb hb1
  obtain ⟨a, ha⟩ := hU L l₀ h4C h4T
  obtain ⟨Cr, r, hr⟩ := hresb 𝕜 n L 0 N
  obtain ⟨N₀, C₀, a₀, hG⟩ := hJb 𝕜 μ n c (lam μ c) hln L 0 (DegreeMulRankAddOne 𝕜 n)
  have hGd : Gd (lam μ c) L 0 a₀ := ⟨N₀, C₀, hG⟩
  set A : ℕ := max 1 (max ⌈((L.getD n 0).2.re + a₀) * dd 𝕜⌉₊ ⌈2 * (r + dd 𝕜 / 2 * (L.getD n 0).2.re + K)⌉₊) with hA
  have hA0 : 0 < A := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hA1 : (L.getD n 0).2.re + a₀ ≤ (A : ℝ) / dd 𝕜 := by
    rw [le_div_iff₀ (realDegree_pos₈ 𝕜)]
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
  have hA2 : 2 * (r + dd 𝕜 / 2 * (L.getD n 0).2.re + K) ≤ (A : ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
  set e : CharacterEntry := -(A : ℤ) • tau 𝕜 with he
  have he2 : e.2.re = -((A : ℝ) / dd 𝕜) := by
    have e0 : e.2 = ((-((A : ℝ) / dd 𝕜) : ℝ) : ℂ) := by
      show (-(A : ℤ)) • (1 / (dd 𝕜 : ℂ)) = _
      rw [zsmul_eq_mul]; push_cast; ring
    rw [e0, Complex.ofReal_re]
  clear_value e
  have hE : ∀ i < n, (sh1 L n e).getD i 0 = L.getD i 0 := (hlst n L 0 0 e 0).2.2.2.2.1
  have hDn : (sh1 L n e).getD n 0 = L.getD n 0 + e := (hlst n L 0 0 e 0).2.2.2.1
  have hIIn : NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) (sh1 L n e) = NormalisedPrincipalSeries L := (hlst n L 0 0 e 0).2.2.2.2.2.2 𝕜 _ hE
  refine ⟨a, fun f hf => ?_⟩
  set G := LoweringIterate w k p L A f with hGdef
  have hGm : G ∈ NormalisedPrincipalSeries (n := n + 1) (sh1 L n e) := by rw [he]; exact (hsit 𝕜 n (c0 c) ι w k p hS L A).1 f hf
  obtain ⟨m1, m2, m3⟩ := hu1b 𝕜 n L A G (by rw [← he]; exact hGm)
  obtain ⟨_, _, hk⟩ := hk3 𝕜 (n + 1) (sh1 L n e) 0 N
  obtain ⟨B, hB⟩ := (hk _ (fun i _ => by simp) G hGm).1
  have hdec : ∀ y, PBk N (JacquetFunctionals.res (fun g => vv 0 g ^ A * G g) y) (Cr * B * nx y ^ (-K)) := by
    intro y
    rw [m2]
    have h := hr (sh1 L n e) (fun i hi => by rw [hE i hi]; simp) G hGm B hB y
    have hpos : 0 < nx y := lt_of_lt_of_le one_pos (normWeight_ge_one y)
    have h0 : 0 ≤ Cr * B := by
      have := (norm_nonneg _).trans (h [] (Nat.zero_le _) 1 (by simp [IsUnitaryGL]))
      exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos hpos _)
    have hexp : r + dd 𝕜 / 2 * ((sh1 L n e).getD n 0).2.re ≤ -K := by
      rw [hDn, Prod.snd_add, Complex.add_re, he2]
      have : (dd 𝕜 : ℝ) / 2 * ((A : ℝ) / dd 𝕜) = A / 2 := by field_simp [(realDegree_pos₈ 𝕜).ne']
      nlinarith
    intro w' hw' x hx
    exact (h w' hw' x hx).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (normWeight_ge_one y) hexp) h0)
  rw [hu1 𝕜 n c ι w k p L l hS hC hT A f hf, h3 _ m1 (m3 hA0) ⟨Cr * B, hdec⟩, hX.2 L 0 a₀ hGd L (fun i _ => by simp) A hA1 f hf]
  unfold LoweredFirstRowIntegral FirstRowIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show l (TT L (JacquetFunctionals.res (fun g => vv 0 g ^ A * G g) y) _) * _ = a * (lam μ c L (JacquetFunctionals.res G y) * _)
  rw [← h40, m2, ha _ (by rw [← hIIn]; exact (hres 𝕜 n (sh1 L n e) y).1 G hGm)]
  ring

end GeneralLinearForms.Proofs₂.JacquetUniquenessInductiveStep
