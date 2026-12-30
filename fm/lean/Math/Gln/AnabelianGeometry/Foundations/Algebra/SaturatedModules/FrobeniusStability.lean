import Gln.AnabelianGeometry.Foundations.Algebra.SaturatedModules.ThetaPreimage

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open Polynomial PsiSemilinearData

variable (X : FrobeniusLevelData)

def ThetaZeroVec {n : ℕ} (n0 : ℕ) (x0 : Fin X.t → ℕ) (x : Fin n → X.A) : Fin n → X.A :=
  fun c => X.ThetaOperator₂ n0 x0 0 (x c)

theorem image_thetaZeroVec_saturatedFrobeniusSpan (hX : X.IsFrobeniusLevelData) {n : ℕ} (n0 : ℕ) (x0 : Fin X.t → ℕ)
    (N : Submodule X.Wk (Fin n → X.A)) (hN : X.IsMulStable N) (hs : X.IsSaturated N) :
    X.ThetaZeroVec n0 x0 '' (X.SaturatedFrobeniusSpan n0 x0 N : Set (Fin n → X.A)) = N := by
  ext v
  constructor
  · rintro ⟨x, ⟨D, hD, hx⟩, rfl⟩
    have := finite_of_isFrobeniusLevelData X hX
    obtain ⟨D', hD', hF⟩ := ExpandPowerDivisibility.exists_mul_eq_expand_pow_of_isUnit_coeff X.pk X.κ X.q n0 rfl (maximalIdeal_eq_span_of_isFrobeniusLevelData X hX)
      (pow_level_eq_zero_of_isFrobeniusLevelData X hX) D hD
    apply hs _ (D ^ X.κ) hF
    have h1 := Dy_mul_mem_of_isMulStable X _ (isMulStable_twistedFrobeniusSpan X n0 x0 N) D' _ hx
    have h2 := theta_mem_of_mem_twistedFrobeniusSpan X hX n0 x0 N hN _ h1
    convert h2 using 2 with c
    have e : X.EvalAtCoordinate D' * (X.EvalAtCoordinate D * x c) = X.Dt.si^[n0] (X.EvalAtCoordinate (D ^ X.κ)) * x c := by
      rw [← mul_assoc, ← Dy_map_mul, mul_comm D', hD', Dy_expand_eq_si_iterate X hX]
    rw [e, thetaOperator_zero_frobenius_mul]
    rfl
  · intro hv
    refine ⟨fun c => X.TwistUnitInv x0 * X.Dt.si^[n0] (v c), ?_, ?_⟩
    · apply le_polynomialSaturation
      apply Submodule.subset_span
      refine ⟨1, v, hv, ?_⟩
      funext c
      rw [Dy_map_one, one_mul]
    · funext c
      exact thetaOperator_zero_twistUnit_inv_mul_frobenius X hX n0 x0 (v c)

theorem image_iter (hX : X.IsFrobeniusLevelData) {n : ℕ} (n0 : ℕ) (x0 : Fin X.t → ℕ) (j : ℕ) :
    ∀ (N : Submodule X.Wk (Fin n → X.A)), X.IsMulStable N → X.IsSaturated N →
    (X.ThetaZeroVec n0 x0)^[j] '' ((X.SaturatedFrobeniusSpan n0 x0)^[j] N : Set (Fin n → X.A)) = N := by
  induction j with
  | zero => intro N _ _; simp
  | succ j ih =>
    intro N hN hs
    rw [Function.iterate_succ_apply' (X.SaturatedFrobeniusSpan n0 x0), Function.iterate_succ, Set.image_comp,
      image_thetaZeroVec_saturatedFrobeniusSpan X hX n0 x0 _ (by
        rcases j with _ | j
        · exact hN
        · rw [Function.iterate_succ_apply']; exact isMulStable_saturatedFrobeniusSpan X n0 x0 _) (by
        rcases j with _ | j
        · exact hs
        · rw [Function.iterate_succ_apply']; exact saturatedFrobeniusSpan_sat X n0 x0 _), ih N hN hs]

theorem le_Ps (hX : X.IsFrobeniusLevelData) {n : ℕ} (n0 : ℕ) (x0 : Fin X.t → ℕ)
    (M : Submodule X.Wk (Fin n → X.A)) (hM : X.IsMulStable M) (hT : X.IsThetaStable n0 x0 M) :
    X.PolynomialSaturation M hM ≤ X.SaturatedFrobeniusSpan n0 x0 (X.PolynomialSaturation M hM) := by
  intro m hm
  apply le_polynomialSaturation
  have hT' := sat_stab X hX n0 x0 M hM hT
  have hmem : ∀ k, (fun c => X.ThetaOperator₂ n0 x0 0 (X.YInverse hX ^ k * m c)) ∈
      X.PolynomialSaturation M hM :=
    fun k => hT' _ (yInverse_pow_mul_mem_polynomialSaturation X hX M hM k m hm)
  have e : m = ∑ k ∈ Finset.range (X.q ^ n0), (fun c => X.EvalAtCoordinate (Polynomial.X ^ k) *
      (X.TwistUnitInv x0 * X.Dt.si^[n0] (X.ThetaOperator₂ n0 x0 0 (X.YInverse hX ^ k * m c)))) := by
    funext c
    rw [Finset.sum_apply]
    have hd := eq_sum_iterate_psi_mul_coordinate_pow X hX n0 (X.TwistUnit x0 * m c)
    calc m c = X.TwistUnitInv x0 * (X.TwistUnit x0 * m c) := by
          rw [TwistUnitInv, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
      _ = _ := by
        conv_lhs => rw [hd]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Dy_map_pow, Dy_X_eq_y, thetaOperator_zero_eq_iterate_psi_twistUnit_mul]
        have : X.TwistUnit x0 * m c * X.YInverse hX ^ k =
            X.TwistUnit x0 * (X.YInverse hX ^ k * m c) := by ring
        rw [this]
        ring
  rw [e]
  exact Submodule.sum_mem _ (fun k _ => Submodule.subset_span ⟨Polynomial.X ^ k, _, hmem k, rfl⟩)

theorem twisted_frobenius_mem_saturation (hX : X.IsFrobeniusLevelData) {n : ℕ} (n0 : ℕ) (x0 : Fin X.t → ℕ)
    (M : Submodule X.Wk (Fin n → X.A)) (hM : X.IsMulStable M) (hT : X.IsThetaStable n0 x0 M)
    (x : Fin n → X.A) (hx : x ∈ X.PolynomialSaturation M hM) :
    (fun c => X.TwistUnitInv x0 * X.Dt.si^[n0] (x c)) ∈ X.PolynomialSaturation M hM := by
  set MM := X.PolynomialSaturation M hM with hMM
  have hMMy : X.IsMulStable MM := isMulStable_sat X M hM
  have hMMs : X.IsSaturated MM := fun x D hD hx => polynomialSaturation_sat X M hM x D hD hx
  let F : ℕ → Submodule X.Wk (Fin n → X.A) := fun j => (X.SaturatedFrobeniusSpan n0 x0)^[j] MM
  have hF1 : ∀ j, X.IsMulStable (F j) := by
    intro j
    rcases j with _ | j
    · exact hMMy
    · simp only [F]
      rw [Function.iterate_succ_apply']
      exact isMulStable_saturatedFrobeniusSpan X n0 x0 _
  have hF2 : ∀ j, X.IsSaturated (F j) := by
    intro j
    rcases j with _ | j
    · exact hMMs
    · simp only [F]
      rw [Function.iterate_succ_apply']
      exact saturatedFrobeniusSpan_sat X n0 x0 _
  have hmono : Monotone F := by
    apply monotone_nat_of_le_succ
    intro j
    induction j with
    | zero => exact le_Ps X hX n0 x0 M hM hT
    | succ j ih =>
      simp only [F] at ih ⊢
      rw [Function.iterate_succ_apply' (X.SaturatedFrobeniusSpan n0 x0) (j + 1),
        Function.iterate_succ_apply' (X.SaturatedFrobeniusSpan n0 x0) j]
      rw [Function.iterate_succ_apply' (X.SaturatedFrobeniusSpan n0 x0) j] at ih
      exact saturatedFrobeniusSpan_mono X n0 x0 _ _ ih
  obtain ⟨j0, hj0⟩ := saturated_chain_eventually_const X hX F hmono hF1 (fun j x D hD hx => hF2 j x D hD hx)
  have hEq : F (j0 + 1) = F j0 := hj0 (j0 + 1) (by omega)
  have h1 := image_iter X hX n0 x0 j0 (X.SaturatedFrobeniusSpan n0 x0 MM)
    (isMulStable_saturatedFrobeniusSpan X n0 x0 _) (saturatedFrobeniusSpan_sat X n0 x0 _)
  have h2 := image_iter X hX n0 x0 j0 MM hMMy hMMs
  have h3 := congrArg (fun N : Submodule X.Wk (Fin n → X.A) =>
    (X.ThetaZeroVec n0 x0)^[j0] '' (N : Set (Fin n → X.A))) hEq
  simp only [F] at h3
  rw [Function.iterate_succ_apply] at h3
  have hPs : (X.SaturatedFrobeniusSpan n0 x0 MM : Set (Fin n → X.A)) = MM := h1.symm.trans (h3.trans h2)
  have hxL : (fun c => X.TwistUnitInv x0 * X.Dt.si^[n0] (x c)) ∈ X.SaturatedFrobeniusSpan n0 x0 MM :=
    le_polynomialSaturation X _ _ (Submodule.subset_span ⟨1, x, hx, by
      funext c
      rw [Dy_map_one, one_mul]⟩)
  have : (fun c => X.TwistUnitInv x0 * X.Dt.si^[n0] (x c)) ∈ (MM : Set (Fin n → X.A)) :=
    hPs ▸ hxL
  exact this

end FrobeniusLevelData
end Hzk
end G
end PadicSections
