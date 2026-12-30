import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.RamifiedFirstRow
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.FirstRow.Unramified
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.LimitFunction.TorusEquivariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.InductiveStep.RowSeriesIdentity
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.FirstRow.ReductionUnramified

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical Topology
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis

namespace GeneralLinearForms.Proofs₂.FirstRowRamified
open GeneralLinearForms.Proofs₂.RowBlockIntegral (q_gt)
open GeneralLinearForms.Proofs₂.GammaLimitFunction (unramifiedCharacter_eq_zpow)
open GeneralLinearForms.Proofs₂.GammaInductiveStep (laurentSeries_coeff_of_vanishing)
open GeneralLinearForms.Proofs₂.FirstRowReductionUnramified (partialScalar_one₄)

theorem laurentSeries_shift (C : ℂ) (a : ℤ) (b : ℤ → ℂ) (e₀ : ℤ) (h : ∀ e < e₀, b e = 0) : ls (fun e => C * b (e - a)) = HahnSeries.single a C * ls b := by
  ext e
  rw [HahnSeries.coeff_single_mul, laurentSeries_coeff_of_vanishing h, laurentSeries_coeff_of_vanishing (e₀ := e₀ + a) fun e he => by rw [h (e - a) (by omega), mul_zero]]

variable {k : Type} [Field k] [NumberField k] {v : Pl k}

theorem unramifiedCharacter_mul {z : ℂ} (hz : z ≠ 0) (x y : (v.adicCompletion k)ˣ) : chU v [z] 0 (x * y) = chU v [z] 0 x * chU v [z] 0 y := by
  unfold chU
  have : ([z].getD 0 1 : ℂ) = z := rfl
  rw [this, ← Complex.cpow_add _ _ hz, Units.val_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.2 x.ne_zero) (norm_ne_zero_iff.2 y.ne_zero)]
  congr 1
  push_cast; ring

theorem shell (B : AdeleComponentProperties k) (μ : Measure (v.adicCompletion k)) (χ : (v.adicCompletion k)ˣ → ℂ) (z : ℂ) (e : ℤ) :
    ∫ x in {x : v.adicCompletion k | Valued.v x = WithZero.exp (-e)}, psi (ev v x) * e0 v (fun u => χ u * chU v [z] 0 u) x ∂μ =
      z ^ e * ∫ x in {x : v.adicCompletion k | Valued.v x = WithZero.exp (-e)}, psi (ev v x) * e0 v χ x ∂μ := by
  have ms : MeasurableSet {x : v.adicCompletion k | Valued.v x = WithZero.exp (-e)} := by
    have : {x : v.adicCompletion k | Valued.v x = WithZero.exp (-e)} = {x | ‖x‖ = q v ^ (-e)} := Set.ext fun x => (B.nrm v x).2.1 e
    rw [this]; exact (isClosed_eq continuous_norm continuous_const).measurableSet
  rw [← integral_const_mul]
  refine setIntegral_congr_fun ms fun x hx => ?_
  have hn : ‖x‖ = q v ^ (-e) := ((B.nrm v x).2.1 e).1 hx
  show psi (ev v x) * e0 v (fun u => χ u * chU v [z] 0 u) x = z ^ e * (psi (ev v x) * e0 v χ x)
  unfold e0
  by_cases h : x = 0
  · simp [h]
  · rw [dif_neg h, dif_neg h]
    show _ * (_ * chU v [z] 0 (Units.mk0 x h)) = _
    rw [unramifiedCharacter_eq_zpow [z] 0 (Units.mk0 x h) e hn]
    show _ * (_ * z ^ e) = _
    ring

theorem main : AdelicAnalysis.St_bas → FirstRowOperatorRadicalInvariant → FirstRowRamifiedCharacter → GaussSumSingleShell → LocalZetaFunction.St_ball → LocalZetaFunction.St_ser → LocalZetaFunction.St_chr → RamifiedFirstRowMonomialFactor := by
  intro hb hA hB hG hball hser hchr
  intro k _ _ v μ _ ϖ t ξ m z t' lab hξ hz ht' ht1
  obtain ⟨ρ₀, hch⟩ := hchr k v
  obtain ⟨d, γ, hγ, hT⟩ := hG k v μ ϖ t ξ lab hξ
  have hq := q_gt v
  have hq0 : 0 < q v := lt_trans zero_lt_one hq
  obtain ⟨t2, n2, l2, lt, lt'⟩ : ∃ t2 : v.adicCompletion k, t2 ≠ 0 ∧ ‖t2‖ < 1 ∧ ‖t2‖ ≤ ‖t‖ ∧ ‖t2‖ ≤ ‖t'‖ := by
    rcases le_total ‖t‖ ‖t'‖ with h | h
    · exact ⟨t, lab.2.1, lab.2.2, le_rfl, h⟩
    · exact ⟨t', ht', ht1, h, le_rfl⟩
  filter_upwards [hA k v μ m t2 n2 l2, eventually_gt_atTop 0, eventually_ge_atTop (q v ^ (-d))] with R hR hR0 hRd
  obtain ⟨c₁, hc₁, hAf⟩ := hR
  refine ⟨c₁ * γ * z ^ d * (q v : ℂ) ^ d, d, mul_ne_zero (mul_ne_zero (mul_ne_zero hc₁ hγ) (zpow_ne_zero _ hz))
    (zpow_ne_zero _ (by exact_mod_cast hq0.ne')), fun f hLj heq => ?_⟩
  have hLj2 : HasLevelAlong v (MonoidHom.id _) t2 f := fun κ hκ g => hLj κ ⟨hκ.1, fun a b => (hκ.2 a b).trans lt'⟩ g
  have hTs : TruncatedTraceCharacter₂ v m R ∈ TsF (v.adicCompletion k) m := (hball k v m _ ρ₀ 1 R hch norm_one.le hR0).1
  obtain ⟨e₀, he₀⟩ := (hser k v m μ _ (MonoidHom.id _) (fun _ => 0) t2 0 n2 (fun _ _ _ => rfl) (fun _ => by simp) _ hTs).1
  unfold sr
  rw [← laurentSeries_shift _ d _ e₀ fun e he => by simp [he₀ e he, LocalMatrixIntegral]]
  congr 1
  funext e
  rw [hAf f hLj2 (fun x g => by have := heq x 1 g; rw [partialScalar_one₄, mul_one] at this; rw [this]; simp [chU]) e,
    hB k v μ m (fun u => cx v ξ.1 u * chU v [z] 0 u) t2 R n2 hR0 (fun x y => by rw [map_mul, unramifiedCharacter_mul hz]; ring)
      (fun x hx h1 => by
        have : ξ.1 x = 1 := ξ.2.2 x (hx.trans lt)
        simp [cx, this, chU, h1]) f hLj2 heq e]
  rw [finsum_eq_single _ d fun e₁ he₁ => by rw [shell (hb k), hT e₁, if_neg he₁]; simp]
  rw [if_pos hRd, shell (hb k), hT d, if_pos rfl]
  have hw : ((q v ^ ((e : ℝ) * ((m + 1 : ℕ) + 1) / 2) : ℝ) : ℂ) * ((q v ^ (-(d : ℝ) * m / 2) : ℝ) : ℂ) * ((q v ^ (-((e - d : ℤ) : ℝ) / 2) : ℝ) : ℂ) =
      (q v : ℂ) ^ d * ((q v ^ (((e - d : ℤ) : ℝ) * (m + 1) / 2) : ℝ) : ℂ) := by
    have : (q v : ℂ) ^ d = ((q v ^ ((d : ℤ) : ℝ) : ℝ) : ℂ) := by rw [Real.rpow_intCast]; push_cast; rfl
    rw [this, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_add hq0, ← Real.rpow_add hq0, ← Real.rpow_add hq0]
    congr 2
    push_cast; ring
  linear_combination (c₁ * z ^ d * γ * LocalMatrixIntegral μ (MonoidHom.id _) (restrictToDetValuation (e - d) (TruncatedTraceCharacter₂ v m R)) (NormalizedBlockRestriction v (Nat.add_comm 1 m) f 1) 1) * hw

end GeneralLinearForms.Proofs₂.FirstRowRamified
