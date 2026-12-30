import Gln.AnabelianGeometry.Foundations.Algebra.ThetaFixedVectors.FrobeniusLift

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open PsiSemilinearData

variable (X : FrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ)

theorem act_twistProduct (hX : X.IsFrobeniusLevelData) (hG : X.Good n0 x0) (de : X.LevelGaloisGroup) (hde : de ∈ X.DeP) (i : ℕ) :
    X.act de (TwistProduct X x0 i) = TwistProduct X x0 i := by
  have hZ := H_index_eq_y_pow_mul₂ X hX
  have hlift := frobenius_lift_pow_eq_of_sub_mem_pIdeal X hX
  obtain ⟨hκ, hmax, hpk, hfin, hchar, hp, hF1, hyu, hsiW, hsiy, hsimod, hredW, hker, hfd, hgal, hff, hD0, hD0c, hrange, hact, hhist, hcard⟩ := hX
  obtain ⟨hlt, hdvd, hfix, hnot, hcusp, hi0⟩ := hG
  set P : X.A := ∏ j, (X.h j : X.A) ^ (x0 j) with hP
  have hred : X.red (X.act de P - P) = 0 := by
    rw [map_sub, (hact de).2.2, hP, map_prod]
    simp only [map_pow]
    have := hfix de hde
    unfold hpow hb at this
    rw [this, sub_self]
  have hmem : X.act de P - P ∈ X.pA := by rw [← hker]; exact hred
  have hPe := hlift _ _ hmem
  have hfull : TwistProduct X x0 (x0 X.ist) = P ^ (X.q ^ (X.κ - 1)) := by
    unfold TwistProduct
    rw [Function.update_eq_self, hP, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold H; rw [← pow_mul, ← pow_mul, mul_comm]
  have hZf : X.act de (X.H X.ist) = X.H X.ist := by rw [hZ, map_pow, (hact de).1]
  have hZu : IsUnit (X.H X.ist) := by rw [hZ]; exact hyu.pow _
  have h0 : X.act de (TwistProduct X x0 0) = TwistProduct X x0 0 := by
    have e1 : X.act de (TwistProduct X x0 (x0 X.ist)) = TwistProduct X x0 (x0 X.ist) := by
      rw [hfull, map_pow, hPe]
    have e2 := twistProduct_add X x0 0 (x0 X.ist)
    rw [zero_add] at e2
    rw [e2, map_mul, map_pow, hZf] at e1
    exact (hZu.pow _).mul_left_inj.mp e1
  have e3 := twistProduct_add X x0 0 i
  rw [zero_add] at e3
  rw [e3, map_mul, map_pow, hZf, h0]

theorem thetaOperator_act_comm (hX : X.IsFrobeniusLevelData) (hG : X.Good n0 x0) (de : X.LevelGaloisGroup) (hde : de ∈ X.DeP)
    (i : ℕ) (a : X.A) : X.ThetaOperator₂ n0 x0 i (X.act de a) = X.act de (X.ThetaOperator₂ n0 x0 i a) := by
  have hf := act_twistProduct X n0 x0 hX hG de hde i
  obtain ⟨hκ, hmax, hpk, hfin, hchar, hp, hF1, hyu, hsiW, hsiy, hsimod, hredW, hker, hfd, hgal, hff, hD0, hD0c, hrange, hact, hhist, hcard⟩ := hX
  have := iterate_psi_ringHom_comm X (X.act de : X.A →+* X.A) (by simpa using (hact de).1)
    (by simpa using (hact de).2.1) n0 (TwistProduct X x0 i * a)
  rw [thetaOperator_eq_iterate_psi_twistProduct_mul, thetaOperator_eq_iterate_psi_twistProduct_mul]
  conv_lhs => rw [← hf, ← map_mul]
  simpa using this

end FrobeniusLevelData
end Hzk
end G
end PadicSections
