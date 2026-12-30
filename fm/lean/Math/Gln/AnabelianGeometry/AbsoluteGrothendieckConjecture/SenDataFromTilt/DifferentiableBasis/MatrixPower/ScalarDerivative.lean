import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.MatrixPower.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.MatrixPower.UnitLogarithm

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

instance padicInt_nhdsNE_zero_neBot : (𝓝[≠] (0 : ℤ_[p])).NeBot := by
  have hp : ‖(p : ℤ_[p])‖ < 1 := by rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have h1 : Tendsto (fun n : ℕ => (p : ℤ_[p]) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp
  have h2 : Tendsto (fun n : ℕ => (p : ℤ_[p]) ^ n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h1, Eventually.of_forall fun n => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact pow_ne_zero n (by exact_mod_cast (Fact.out : p.Prime).ne_zero)⟩
  exact h2.neBot

theorem exists_padicPow_diff_quotient_limit (hp3 : 3 ≤ p) (u : ℤ_[p]) (L : ℕ) (hL : 1 ≤ L)
    (hu : ‖u - 1‖ = (p : ℝ) ^ (-(L : ℤ))) :
    ∃ lam : ℂ_[p], ‖lam‖ = ‖u - 1‖ ∧
      Tendsto (fun a : ℤ_[p] => ‖(((a : ℚ_[p]) : ℂ_[p]))⁻¹ *
        ((((padicIntBinomialPow p u a : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) - 1) - lam‖) (𝓝[≠] 0) (𝓝 0) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have htp : ‖u - 1‖ ≤ (p : ℝ)⁻¹ := by
    rw [hu, zpow_neg, zpow_natCast]
    exact inv_anti₀ hp0 (by simpa using pow_le_pow_right₀ hp1.le hL)
  have hT1 : ‖u - 1‖ < 1 := lt_of_le_of_lt htp (inv_lt_one_of_one_lt₀ hp1)
  let Y : nullColMatrix ℂ_[p] Unit := padicScalarMatrixHom u
  have hY1 : Y - 1 = padicScalarMatrixHom (u - 1) := by simp [Y, map_sub]
  have hYn : ‖Y - 1‖ ≤ ‖u - 1‖ := by rw [hY1]; exact padicScalarMatrixHom_norm _
  have hYT : ‖Y - 1‖ < 1 := lt_of_le_of_lt hYn hT1
  have hmp : ∀ a, matrixPadicPow p Y a = padicScalarMatrixHom (padicIntBinomialPow p u a) := by
    intro a
    have hs := summable_ringChoose_mul_pow (RingHom.id ℤ_[p]) (fun x => PadicInt.norm_le_one x) hT1 a
    have hm := (hs.hasSum.map (padicScalarMatrixHom (p := p) (J := Unit)) padicScalarMatrixHom_cont).tsum_eq
    rw [matrixPadicPow_eq_binomialSeriesEval, padicIntBinomialPow_eq_binomialSeriesEval]
    unfold binomialSeriesEval
    rw [← hm, hY1]
    refine tsum_congr (fun k => ?_)
    simp only [Function.comp_apply, RingHom.id_apply, map_mul, map_pow]
  obtain ⟨-, -, -, -, Λ, -, hΛ⟩ := matrixPadicPowProps_holds (p := p) Unit Y (hYn.trans htp)
  have hent : ∀ x : ℤ_[p], (padicScalarMatrixHom x : nullColMatrix ℂ_[p] Unit).1 () () =
      algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p]) := fun x => by
    show (nullColScalarMatrix _ : nullColMatrix ℂ_[p] Unit).1 () () = _
    rw [nullColScalarMatrix_val_apply]; simp [infiniteIdentityMatrix]; rfl
  have hone : (1 : nullColMatrix ℂ_[p] Unit).1 () () = 1 := by rw [nullColMatrix_val_one]; simp [infiniteIdentityMatrix]
  refine ⟨Λ.1 () (), ?_, ?_⟩
  ·
    have hnorm := (padicIntPowLogProps_holds (p := p) hp3 u L hL hu).2.2.1
    set q : ℤ_[p] → ℂ_[p] := fun a => (((a : ℚ_[p]) : ℂ_[p]))⁻¹ *
        ((((padicIntBinomialPow p u a : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) - 1) with hq
    have hqn : ∀ a : ℤ_[p], a ≠ 0 → ‖q a‖ = ‖u - 1‖ := by
      intro a ha
      have ha' : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
      simp only [hq, norm_mul, norm_inv]
      have e1 : ‖(((a : ℚ_[p]) : ℂ_[p]))‖ = ‖a‖ := by
        show ‖algebraMap ℚ_[p] ℂ_[p] (a : ℚ_[p])‖ = ‖a‖
        rw [padicComplex_norm_algebraMap, PadicInt.padic_norm_e_of_padicInt]
      have e2 : ‖((((padicIntBinomialPow p u a : ℤ_[p]) : ℚ_[p]) : ℂ_[p]) - 1)‖ = ‖padicIntBinomialPow p u a - 1‖ := by
        show ‖algebraMap ℚ_[p] ℂ_[p] ((padicIntBinomialPow p u a : ℤ_[p]) : ℚ_[p]) - 1‖ = _
        rw [← map_one (algebraMap ℚ_[p] ℂ_[p]), ← map_sub, padicComplex_norm_algebraMap,
          ← PadicInt.coe_one, ← PadicInt.coe_sub, PadicInt.padic_norm_e_of_padicInt]
      rw [e1, e2, hnorm, ← mul_assoc, inv_mul_cancel₀ ha', one_mul]
    have hlim : Tendsto q (𝓝[≠] 0) (𝓝 (Λ.1 () ())) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun a => ?_) hΛ
      have he := nullColMatrix_norm_entry_le (nullColScalarMatrix (((a : ℚ_[p]) : ℂ_[p]))⁻¹ * (matrixPadicPow p Y a - 1) - Λ) () ()
      refine le_trans (le_of_eq ?_) he
      rw [nullColMatrix_val_sub, Pi.sub_apply, Pi.sub_apply, scal_mul_val, nullColMatrix_val_sub, Pi.sub_apply,
        Pi.sub_apply, hmp, hent, hone]
      rfl
    have h2 := hlim.norm
    have h3 : Tendsto (fun a => ‖q a‖) (𝓝[≠] 0) (𝓝 ‖u - 1‖) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact (hqn a ha).symm
    exact tendsto_nhds_unique h2 h3
  · refine squeeze_zero (fun _ => norm_nonneg _) (fun a => ?_) hΛ
    have he := nullColMatrix_norm_entry_le (nullColScalarMatrix (((a : ℚ_[p]) : ℂ_[p]))⁻¹ * (matrixPadicPow p Y a - 1) - Λ) () ()
    refine le_trans (le_of_eq ?_) he
    rw [nullColMatrix_val_sub, Pi.sub_apply, Pi.sub_apply, scal_mul_val, nullColMatrix_val_sub, Pi.sub_apply,
      Pi.sub_apply, hmp, hent, hone]
    rfl

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
