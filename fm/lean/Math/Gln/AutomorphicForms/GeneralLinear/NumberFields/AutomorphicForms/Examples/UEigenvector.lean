import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.SatakeParametersRankTwo
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Theorem

open NumberField RamanujanSelberg Matrix Matrix.GeneralLinearGroup MeasureTheory Filter
open RankTwoForms.Statement (diagonalGL)

noncomputable section
namespace GeneralLinearForms.Examples₂
open GeneralLinearForms.Main.Top GeneralLinearForms.RankinSelbergDefinitions

namespace Sharp7
variable {K : Type} [Field K] [NumberField K] {v : Pl K}

theorem upper_mem {x : v.adicCompletion K} (h : x ∈ v.adicCompletionIntegers K) : upperRightHom x ∈ KO v 2 := by
  refine ⟨upperRightHom ⟨x, h⟩, Units.ext (Matrix.ext fun a b => ?_)⟩
  fin_cases a <;> fin_cases b <;> simp

section
variable {A : Type} [CommRing A] (t : Aˣ)
theorem upper_mul (x : A) : upperRightHom x * diagonalGL 1 t = diagonalGL 1 t * upperRightHom (x * t) := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [diagonalGL]
theorem diag_mul : diagonalGL t 1 * diagonalGL 1 t = blockScalarDiagonal 2 t := by
  rw [RankTwoSatakeParameters.dia_two_eq_diagonalGL]; ext a b; fin_cases a <;> fin_cases b <;> simp [diagonalGL]
end

theorem cusp {n : ℕ} {φ : G K n → ℂ} (h : IsCuspForm φ) {c : ℂ} (hc : 1 < ‖c‖) (t : G K n) : IsCuspForm fun g => c * φ g - φ (g * t) := by
  have := s_Ra_adelesLocallyCompact K
  obtain ⟨C, hC⟩ := h.bdd
  have cu := (adelicAnalysis_cusp_holds K n φ).1 h
  have ct := h.cont
  refine (adelicAnalysis_cusp_holds K n _).2 (by fun_prop) ⟨fun γ g q => ?_, fun i h0 hn g => ?_⟩ (fun z => ?_) ⟨‖c‖ * C + C, fun g => ?_⟩ fun z => h.ne (funext fun g => ?_)
  · show c * φ (rat γ * g) - φ (rat γ * g * t) = _
    rw [mul_assoc, cu.1 γ _ q, cu.1 γ _ q]
  · have cb : Continuous fun y : Blk n i → Ad K => blk y := continuous_matrix fun a b => by
      simp only [blk, of_apply]; split_ifs <;> fun_prop
    have cn : Continuous fun y : Blk n i → Ad K => uni y := Units.continuous_iff.2 ⟨continuous_const.add cb, continuous_const.sub cb⟩
    have a := cu.2 i h0 hn g
    have b := cu.2 i h0 hn (g * t)
    simp only [avg, ← mul_assoc] at a b ⊢
    rw [integral_sub ((adelicAnalysis_average_holds K _).int _ (by fun_prop)) ((adelicAnalysis_average_holds K _).int _ (by fun_prop)), integral_const_mul, a, b, mul_zero, sub_zero]
  · obtain ⟨e, he⟩ := h.cen z
    exact ⟨e, fun g => by rw [mul_assoc, he, he]; ring⟩
  · exact (norm_sub_le _ _).trans (add_le_add (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)) (hC _))
  · have p (m : ℕ) : φ (g * t ^ m) = c ^ m * φ g := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ← mul_assoc, ← sub_eq_zero.1 (congrFun z (g * t ^ m)), ih]; ring
    by_contra ne
    obtain ⟨m, hm⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hc).atTop_mul_const (norm_pos_iff.2 ne)).eventually_gt_atTop C).exists
    exact hm.not_ge (by simpa [p] using hC (g * t ^ m))
end Sharp7

theorem s_sharp (K : Type) [Field K] [NumberField K] : St_sharp K := by
  intro v φ α β h s
  obtain ⟨ϖ, hϖ⟩ := (s_Ve_uniformiserAndDetCompatibility K 2 v).1
  have a : ‖α‖ = 1 := Main.SatakeParameterComparison.unramified s_Ra_adelesLocallyCompact adelic_analysis_box_statement adelic_analysis_strong_approximation adelicAnalysis_average_holds adelicAnalysis_cusp_holds RamanujanBound.Main.ramanujan ⟨2, two_pos, φ, h⟩ v _ s α (by simp)
  have q2 : (2 : ℝ) ≤ nm v := (numberFieldPlaces_residueCard_holds K).1 v
  obtain ⟨fx, eq⟩ := (s_cos K v φ α β).1 s
  replace eq := eq ϖ hϖ
  let t := diagonalGL 1 ϖ
  let ψ : G K 2 → ℂ := fun g => rt (nm v) * α * φ g - φ (g * finitePlaceEmbedding v t)
  have st (k) (h1 : k ∈ KO v 2) (h2 : t⁻¹ * k * t ∈ KO v 2) (g) : ψ (g * finitePlaceEmbedding v k) = ψ g := by
    have := fx _ h2 (g * finitePlaceEmbedding v t)
    simp only [map_mul, map_inv, ← mul_assoc, mul_inv_cancel_right] at this
    simp only [ψ, this, fx k h1]
  refine ⟨ψ, Sharp7.cusp h ?_ _, ?_, fun x g => st _ ?_ ?_ g, ϖ, hϖ, fun g => ?_⟩
  · rw [norm_mul, a, mul_one, Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.lt_sqrt zero_le_one]; linarith
  · have o := Proofs₂.EulerProductOnePlace.isOpen_integralGL_adicCompletion₂ (adelic_analysis_basis_statement K) (adelicAnalysis_aux_three_holds K 2) v
    refine isOpen_iff_mem_nhds.2 fun k hk => ?_
    have c1 : Continuous fun x : GL (Fin 2) (v.adicCompletion K) => k⁻¹ * x := by fun_prop
    have c2 : Continuous fun x : GL (Fin 2) (v.adicCompletion K) => t⁻¹ * (k⁻¹ * x) * t := by fun_prop
    filter_upwards [(o.preimage c1).mem_nhds (x := k) (by simp), (o.preimage c2).mem_nhds (x := k) (by simp)] with x h1 h2 g
    rw [← hk g, ← st _ h1 h2 (g * finitePlaceEmbedding v k), mul_assoc, ← map_mul, mul_inv_cancel_left]
  · rw [RankTwoSatakeParameters.uni_eq]; exact Sharp7.upper_mem (x _).2
  · rw [RankTwoSatakeParameters.uni_eq, mul_assoc, Sharp7.upper_mul, inv_mul_cancel_left]
    refine Sharp7.upper_mem (mul_mem (x _).2 ?_)
    show Valued.v ϖ.val ≤ 1
    rw [hϖ, ← WithZero.exp_zero, WithZero.exp_le_exp]; decide
  · have : Finite (𝓞 K ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
    have := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
    have uv (b : 𝓞 K) : φ (g * finitePlaceEmbedding v (upperRightHom (algebraMap (𝓞 K) _ b) * diagonalGL ϖ 1) * finitePlaceEmbedding v t) = α * β * φ g := by
      rw [mul_assoc, ← map_mul, mul_assoc, Sharp7.diag_mul, map_mul, ← mul_assoc, (eq _).2,
        fx _ (Sharp7.upper_mem (x := algebraMap (𝓞 K) _ b) (IsDedekindDomain.HeightOneSpectrum.coe_algebraMap_mem _ _ v b))]
    have cd : (Fintype.card (𝓞 K ⧸ v.asIdeal) : ℂ) = rt (nm v) * rt (nm v) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), ← Nat.card_eq_fintype_card]; rfl
    have u := (eq g).1
    show opU v ϖ ψ g = _
    rw [RankTwoSatakeParameters.heckeOperatorU_eq_finsum, finsum_eq_sum_of_fintype] at u ⊢
    simp only [ψ, uv, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cd]
    rw [eq_sub_of_add_eq u, opV]; ring

end GeneralLinearForms.Examples₂
