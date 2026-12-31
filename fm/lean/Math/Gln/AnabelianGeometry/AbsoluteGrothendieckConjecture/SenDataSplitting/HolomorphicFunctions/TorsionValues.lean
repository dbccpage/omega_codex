import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.RestrictionHolomorphic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.IndependenceAndExponentials

namespace AbsoluteGrothendieck.W71.Fn
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.W71.Ch Filter Topology
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {io : ℂ_[p] →+* CC} {h : ℕ} {β : (Fin h → ℤ_[p]) → CC}

theorem eq_map_tsum_of_hasSum {ι : Type} (hio : ∀ a, ‖io a‖ = ‖a‖) {x : ι → ℂ_[p]} {c : CC}
    (hx : HasSum (fun d => io (x d)) c) : c = io (∑' d, x d) := by
  have h1 : Tendsto x cofinite (𝓝 0) := by
    have := hx.summable.tendsto_cofinite_zero.norm
    rw [norm_zero] at this
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (this.congr fun d => hio _)
  have h2 := (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero h1).hasSum
  exact hx.unique (h2.map io (AddMonoidHomClass.isometry_of_norm io hio).continuous)

theorem fn_val [CompleteSpace CC] [IsAlgClosed CC] (hio : ∀ a, ‖io a‖ = ‖a‖)
    (hβ : ∀ a, β a = ∑ i, io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) (f : padicComplexPowerSeries p h)
    (hf : ∀ ρ ∈ admissibleNormRadii ℂ_[p] p, f ∈ tateAlgebraEqualRadius ℂ_[p] h ρ) (ψ : AddChar (Fin h → ℤ_[p]) CC)
    (ζ : Fin h → ℂ_[p]) (hψ : Tors β ψ) (hζ : ∀ i, ψ (Pi.single i 1) = io (ζ i)) :
    val β ψ (onS io β f) = io (MvPowerSeries.constantCoeff (shift p ζ f)) := by
  obtain ⟨r, hr⟩ := exists_isGenericTrivialRadius hio hβ hψ
  obtain ⟨Ξ, -, hΞ⟩ := fn_Xi hio hβ hr.1
  obtain ⟨G, hG, R, hR, hs⟩ := exists_rep_onS_hasSum hio ⟨fn_padic io hio, hβ, hr.1, hr.2.1, hΞ⟩ f hf
  have e0 : MvPowerSeries.constantCoeff (shift p ζ f) =
      ∑' J : Fin h →₀ ℕ, MvPowerSeries.coeff J f * ∏ i, (ζ i - 1) ^ J i := by
    show shift p ζ f 0 = _
    simp [shift]
  rw [e0, val_eq_sum_char_mul_constantCoeff hio hβ hr (fn_hol hio hβ f hf) Ξ id G hG.2 hG.1]
  refine eq_map_tsum_of_hasSum hio ?_
  have h1 := hasSum_sum (f := fun ξ (d : Fin h →₀ ℕ) =>
    ψ ξ * (io (MvPowerSeries.coeff d f) * PowerSeries.coeff 0 (R d ξ))) fun ξ hξ => (hs ξ hξ).mul_left (ψ ξ)
  have e1 : (fun d : Fin h →₀ ℕ => io (MvPowerSeries.coeff d f * ∏ i, (ζ i - 1) ^ d i)) = fun d =>
      ∑ ξ ∈ Ξ, ψ ξ * (io (MvPowerSeries.coeff d f) * PowerSeries.coeff 0 (R d ξ)) := by
    funext d
    obtain ⟨h2, h3⟩ := fn_val_M hio hβ hψ d
    rw [val_eq_sum_char_mul_constantCoeff hio hβ hr h2 Ξ id (R d) (hR d).2 (hR d).1] at h3
    have h4 : io (∏ i, (ζ i - 1) ^ d i) = ∏ i, (ψ (Pi.single i 1) - 1) ^ d i := by
      simp only [map_prod, map_pow, map_sub, map_one, hζ]
    rw [map_mul, h4, ← h3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ξ _ => by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, id]; ring
  rw [e1]
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply, id] using h1

theorem fn_fun : FunAuxiliaryStatement p := by
  intro CC _ _ _ _ _ io h β hio hβ
  exact ⟨fun r hr f g hf hg => holR_add_mul_derivative (pointMap_padicInt_linear hβ).2.1 r hr f g hf hg, fun ψ hψ => val_add_mul_C_X_es hio hβ ψ hψ,
    fn_fun_ind io hio, conv_es_of_mul_norm_lt io hio, val_one_eq_constantCoeff hio hβ, exists_eq_X_mul_of_val_eq_zero hio hβ, eqv_zero_of_hol_es_mul hio hβ,
    fun y f g hg e => eigenfunction_of_derivative_eq y f g hg e, onZ_th_eq_es₂ hβ,
    fun f hf => ⟨fn_hol hio hβ f hf, fn_val hio hβ f hf⟩⟩
end
end AbsoluteGrothendieck.W71.Fn
