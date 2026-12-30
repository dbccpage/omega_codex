import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FirstRowUnfolding

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical Topology
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis

namespace GeneralLinearForms.Proofs₂.RowBlockIntegral

theorem q_gt {k : Type} [Field k] [NumberField k] (v : Pl k) : 1 < q v := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  have : 1 < Ideal.absNorm v.asIdeal := by omega
  unfold q
  exact_mod_cast this

theorem main : FirstRowOperatorAsIntegral → FirstRowIntegralShellSum → CauchyProductTateSeries → LocalZetaFunction.St_ball → LocalZetaFunction.St_ser → LocalZetaFunction.St_chr → IwahoriForms.TateCharacterIntegralOverShells → St_row := by
  intro hA hB hC hball hser hchr htate
  intro k _ _ v μ _ m z t hz ht ht1
  obtain ⟨ρ₀, hch⟩ := hchr k v
  obtain ⟨d, c₀, hc₀, hT⟩ := htate k v μ _ ρ₀ hch
  have hq := q_gt v
  have hq0 : 0 < q v := lt_trans zero_lt_one hq
  filter_upwards [hA k v μ m t ht ht1, eventually_gt_atTop 0, eventually_ge_atTop (q v ^ (-(d - 1)))] with R hR hR0 hRd
  obtain ⟨c₁, hc₁, hAf⟩ := hR
  refine ⟨c₁ * c₀ * z ^ d, d, mul_ne_zero (mul_ne_zero hc₁ (by exact_mod_cast hc₀.ne')) (zpow_ne_zero _ hz), fun f hLj heq => ?_⟩
  have hTs : TruncatedTraceCharacter₂ v m R ∈ TsF (v.adicCompletion k) m := (hball k v m _ ρ₀ 1 R hch norm_one.le hR0).1
  obtain ⟨e₀, he₀⟩ := (hser k v m μ _ (MonoidHom.id _) (fun _ => 0) t 0 ht (fun _ _ _ => rfl) (fun _ => by simp) _ hTs).1
  unfold sr
  refine hC (q v) z (c₁ * c₀) d _ _ hq hz ⟨e₀, fun e he => by simp [he₀ e he, LocalMatrixIntegral]⟩ fun e => ?_
  rw [hAf f hLj (fun x τ g hτ => by rw [heq]; simp [chU, hτ]) e, hB k v μ m z t R hz ht hR0 f hLj heq e]
  rw [mul_left_comm, mul_assoc c₁]
  congr 1
  rw [← smul_eq_mul, ← smul_eq_mul (a := (c₀ : ℂ)), smul_finsum, smul_finsum]
  refine finsum_congr fun e₁ => ?_
  simp only [smul_eq_mul]
  have h1 := hT 1 e₁ norm_one
  simp only [one_mul] at h1
  have hS : (if q v ^ (-e₁) ≤ R then ∫ x in {x : v.adicCompletion k | Valued.v x = WithZero.exp (-e₁)}, psi (ev v x) ∂μ else 0) =
      c₀ * (q v : ℂ) ^ (-e₁) * (if d ≤ e₁ then 1 - (q v : ℂ)⁻¹ else if e₁ + 1 = d then -(q v : ℂ)⁻¹ else 0) := by
    split_ifs with a1 a2 a3 a2 a3
    · rw [h1, if_pos a2]
    · rw [h1, if_neg a2, if_pos a3]
    · rw [h1, if_neg a2, if_neg a3]
    · exfalso; apply a1
      refine le_trans (zpow_le_zpow_right₀ hq.le ?_) hRd
      omega
    · exfalso; apply a1
      refine le_trans (zpow_le_zpow_right₀ hq.le ?_) hRd
      omega
    · simp
  rw [hS]
  have hw : ((q v ^ ((e : ℝ) * ((m + 1 : ℕ) + 1) / 2) : ℝ) : ℂ) * ((q v ^ (-(e₁ : ℝ) * m / 2) : ℝ) : ℂ) * (q v : ℂ) ^ (-e₁) * ((q v ^ (-((e - e₁ : ℤ) : ℝ) / 2) : ℝ) : ℂ) =
      ((q v ^ (((e - e₁ : ℤ) : ℝ) * (m + 1) / 2) : ℝ) : ℂ) := by
    have : (q v : ℂ) ^ (-e₁) = ((q v ^ ((-e₁ : ℤ) : ℝ) : ℝ) : ℂ) := by rw [Real.rpow_intCast]; push_cast; rfl
    rw [this, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_add hq0, ← Real.rpow_add hq0, ← Real.rpow_add hq0]
    congr 2
    push_cast; ring
  linear_combination (z ^ e₁ * c₀ * (if d ≤ e₁ then 1 - (q v : ℂ)⁻¹ else if e₁ + 1 = d then -(q v : ℂ)⁻¹ else 0) *
    LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation (e - e₁) (TruncatedTraceCharacter₂ v m R)) (NormalizedBlockRestriction v (Nat.add_comm 1 m) f 1) 1) * hw

end GeneralLinearForms.Proofs₂.RowBlockIntegral
