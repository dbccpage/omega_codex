import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.CuspFormComparison

open NumberField RamanujanSelberg Complex
open scoped Pointwise

namespace GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top
open Grand.Edge (power)
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem power_eq_exp_logNormDet (s : ℂ) (g : G k n) : power s g = exp (s * lnd g) := by
  have : RamanujanBound.Change.detPos g = -lnd g := by rw [RamanujanBound.Change.detPos, GaussianFoundations.Ideles.pos_mk, GaussianFoundations.Ideles.inorm_eq]; rfl
  simp [power, this]

theorem power_unit (s : ℂ) (g : G k n) {v : Pl k} {x : AdicGeneralLinear v n} (hx : ‖x.val.det‖ = 1) : power s (g * finitePlaceEmbedding v x) = power s g := by
  rw [Grand.Jacquet.power_mul, power_eq_exp_logNormDet s (finitePlaceEmbedding v x), Proofs₂.BandIdentityComparison.logDet_localEmbed_eq_log_norm_det adelicAnalysis_aux_three_holds adelic_analysis_logarithm_statement, hx]; simp

theorem one_mem_iwahori₂ (v : Pl k) : 1 ∈ iwahoriSet₅ v n := by
  refine ⟨by simp, fun a b => ?_⟩
  obtain rfl | h := eq_or_ne a b
  · simp
  · simpa [h] using! Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem eP_power_mul (s : ℂ) (v : Pl k) (i : Fin n) (φ : G k n → ℂ) (g : G k n) :
    eP v (finitePlaceEmbedding v) i (fun g => power s g * φ g) g = power s g * eP v (finitePlaceEmbedding v) i φ g := by
  rw [eP, eP, ← mul_div_assoc, mul_finsum_mem]
  refine congrArg (· / _) (finsum_mem_congr rfl ?_)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, e⟩ := Classical.epsilon_spec (p := (· ∈ x • iwahoriSet₅ v n)) ⟨_, _, one_mem_iwahori₂ v, rfl⟩
  rw [power_unit]
  rw [← e]
  simp [hx.1, hy.1]

theorem s_untwist (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : Arcs.St_class k → Untwist k := by
  rintro cl n hn ℓ α ⟨φ, hc, h0, hz, ⟨u, δ, ϖ, h1, h2, h3, h4⟩, hv⟩
  obtain ⟨η, hη, e, -⟩ := (adelic_analysis_character_statement k).1 ⟨n, hn, φ, Arcs.LocalZetaIntegralTheory.cusp_of hc h0⟩
  obtain ⟨t, ht⟩ := (adelic_analysis_character_statement k).2 η hη
  obtain ⟨g₀, hg⟩ := Function.ne_iff.1 h0
  have l := adelic_analysis_logarithm_statement k
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hs : (((t / n : ℝ) : ℂ) * I).re = 0 := by rw [re_ofReal_mul, I_re, mul_zero]
  refine ⟨_, hs, _, cl.twist n α _ φ hs hc, Function.ne_iff.2 ⟨g₀, mul_ne_zero (Grand.Jacquet.power_ne_zero _ _) hg⟩, fun z _ g => ?_,
    ⟨u, δ, ϖ, h1, h2, h3, fun c x g hx => ?_⟩, fun v h => ⟨fun x hx g => ?_, fun i => funext fun g => ?_⟩⟩
  · have a : η (z * zr k (-ln z)) = 1 :=
      mul_left_eq_self₀.1 ((e _ g₀).symm.trans (hz _ (show ln _ = 0 by rw [l.mul, (l.zr _).1, add_neg_cancel]) g₀)) |>.resolve_right hg
    rw [map_mul, ht] at a
    rw [power_eq_exp_logNormDet, power_eq_exp_logNormDet, Proofs₂.GodementJacquetDualZetaIntegral.logNormDet_scalar_mul l, show φ (blockScalarDiagonal n z * g) = _ from e z g, ofReal_add, mul_add, exp_add,
      show ((t / n : ℝ) : ℂ) * I * ((n * ln z : ℝ) : ℂ) = -(t * (-ln z : ℝ)) * I by push_cast; field_simp]
    linear_combination (cexp (((t / n : ℝ) : ℂ) * I * lnd g) * φ g) * a
  · simp only [power_unit _ _ ((s_converseTheoremPreliminaries_St_ty1 k n u δ).2.2 c x hx).1, h4 c x g hx, mul_left_comm]
  · simp only [power_unit _ _ hx.1, (hv v h).1 x hx]
  · simp [eP_power_mul, (hv v h).2 i]

end GeneralLinearForms.JacquetLanglandsSteinberg
