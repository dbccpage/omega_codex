import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.Statements
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.ValueTail

namespace PadicSections
namespace Y

theorem aeval_coe_eq_coe_comp {O : Type*} [CommRing O] (Q P : Polynomial O) :
    Polynomial.aeval (P : PowerSeries O) Q = ((Q.comp P : Polynomial O) : PowerSeries O) := by
  have h := Polynomial.aeval_algHom_apply (Polynomial.coeToPowerSeries.algHom O) P Q
  simp only [Polynomial.coeToPowerSeries.algHom_apply, Algebra.algebraMap_self,
    PowerSeries.map_id] at h
  rw [Polynomial.comp_eq_aeval]
  exact h

theorem isAdicSeriesValue_subst_one_add_X_pow_sub_one {O : Type*} [CommRing O] {π w : O} (hw : w ∈ Ideal.span {π}) (n : ℕ)
    (hn : (1 + w) ^ n = 1) (H : PowerSeries O) :
    IsAdicSeriesValue π (H.subst ((1 + PowerSeries.X) ^ n - 1 : PowerSeries O)) w
      (PowerSeries.constantCoeff H) := by
  set Sp : Polynomial O := (1 + Polynomial.X) ^ n - 1 with hSp
  have hS : ((Sp : Polynomial O) : PowerSeries O) = (1 + PowerSeries.X) ^ n - 1 := by
    simp [hSp]
  have hc : PowerSeries.constantCoeff ((1 + PowerSeries.X) ^ n - 1 : PowerSeries O) = 0 := by
    simp
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' hc
  intro M
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · refine ⟨0, fun N _ => ?_⟩
    simp [hM0]
  set Q : Polynomial O := PowerSeries.trunc M H with hQ
  set R : PowerSeries O := H - (Q : PowerSeries O) with hR
  have hRc : ∀ k < M, PowerSeries.coeff k R = 0 := by
    intro k hk
    simp [hR, hQ, Polynomial.coeff_coe, PowerSeries.coeff_trunc, hk]
  obtain ⟨G, hG⟩ := PowerSeries.X_pow_dvd_iff.mpr hRc
  have hXS : (PowerSeries.X : PowerSeries O) ∣ (1 + PowerSeries.X) ^ n - 1 :=
    PowerSeries.X_dvd_iff.mpr hc
  have hRS : ∀ k < M, PowerSeries.coeff k (R.subst ((1 + PowerSeries.X) ^ n - 1 : PowerSeries O))
      = 0 := by
    apply PowerSeries.X_pow_dvd_iff.mp
    rw [hG, PowerSeries.subst_mul hsub, PowerSeries.subst_pow hsub, PowerSeries.subst_X hsub]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hXS M) _
  have hQS : (Q : PowerSeries O).subst ((1 + PowerSeries.X) ^ n - 1 : PowerSeries O) =
      ((Q.comp Sp : Polynomial O) : PowerSeries O) := by
    rw [PowerSeries.subst_coe hsub, ← hS]
    exact aeval_coe_eq_coe_comp Q Sp
  have hHs : H = (Q : PowerSeries O) + R := by rw [hR]; ring
  refine ⟨max M ((Q.comp Sp).natDegree + 1), fun N hN => ?_⟩
  have hdeg : (Q.comp Sp).natDegree < N := lt_of_lt_of_le (Nat.lt_succ_self _)
    (le_trans (le_max_right _ _) hN)
  have hsplit : PowerSeries.trunc N (H.subst ((1 + PowerSeries.X) ^ n - 1 : PowerSeries O)) =
      Q.comp Sp + PowerSeries.trunc N (R.subst ((1 + PowerSeries.X) ^ n - 1 : PowerSeries O)) := by
    conv_lhs => rw [hHs]
    rw [PowerSeries.subst_add hsub, map_add, hQS, PowerSeries.trunc_coe_eq_self hdeg]
  have hev : (Q.comp Sp).eval w = PowerSeries.constantCoeff H := by
    have h0 : Sp.eval w = 0 := by simp [hSp, hn]
    rw [Polynomial.eval_comp, h0, ← Polynomial.coeff_zero_eq_eval_zero, hQ,
      PowerSeries.coeff_trunc, if_pos hMpos, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [hsplit, Polynomial.eval_add, hev, sub_add_cancel_left]
  exact neg_mem (eval_trunc_mem_span_pow_of_coeff_eq_zero hw _ hRS N)

end Y
end PadicSections
