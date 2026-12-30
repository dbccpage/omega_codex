import Gln.AnabelianGeometry.Foundations.Algebra.ThetaFixedVectors.ThetaImage

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusLevelData

open PsiSemilinearData

variable (X : FrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) {n : ℕ}

theorem finite_scalingGalois (hX : X.IsFrobeniusLevelData) : Finite X.DeP := by
  obtain ⟨hκ, hmax, hpk, hfin, hchar, hp, hF1, hyu, hsiW, hsiy, hsimod, hredW, hker, hfd, hgal, hff, hD0, hD0c, hrange, hact, hhist, hcard⟩ := hX
  have : FiniteDimensional X.K0 X.K := hfd
  exact Subtype.finite

theorem thetaOperator_map_zero (j : ℕ) : X.ThetaOperator₂ n0 x0 j 0 = 0 := by
  have h := thetaOperator_map_add X n0 x0 j 0 0
  rw [add_zero] at h
  linear_combination -h

theorem thetaOperator_map_sum (j : ℕ) {ι : Type} (s : Finset ι) (f : ι → X.A) :
    X.ThetaOperator₂ n0 x0 j (∑ i ∈ s, f i) = ∑ i ∈ s, X.ThetaOperator₂ n0 x0 j (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [thetaOperator_map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, thetaOperator_map_add, ih]

theorem galoisSumAction_thetaOperator (hX : X.IsFrobeniusLevelData) (hG : X.Good n0 x0) (i : X.DeP → Fin n → X.Wk) (j : ℕ)
    (a : X.A) : X.galoisSumAction i (X.ThetaOperator₂ n0 x0 j a) = fun c => X.ThetaOperator₂ n0 x0 j (X.galoisSumAction i a c) := by
  have hfin := finite_scalingGalois X hX
  have hW : ∀ c : X.Wk, X.Dt.si (algebraMap X.Wk X.A c) = algebraMap X.Wk X.A c :=
    hX.2.2.2.2.2.2.2.2.1
  classical
  let _ := Fintype.ofFinite X.DeP
  funext c
  unfold galoisSumAction
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, thetaOperator_map_sum]
  refine Finset.sum_congr rfl fun de _ => ?_
  rw [mul_comm (X.act _ a), thetaOperator_algebraMap_mul X n0 x0 hW, thetaOperator_act_comm X n0 x0 hX hG de de.2, mul_comm]

theorem galoisSumAction_iterate_thetaOperator (hX : X.IsFrobeniusLevelData) (hG : X.Good n0 x0) (i : X.DeP → Fin n → X.Wk) (N : ℕ)
    (a : X.A) : X.galoisSumAction i ((X.ThetaOperator₂ n0 x0 0)^[N] a) = fun c => (X.ThetaOperator₂ n0 x0 0)^[N] (X.galoisSumAction i a c) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', galoisSumAction_thetaOperator X n0 x0 hX hG, ih]
    funext c
    rw [Function.iterate_succ_apply']

theorem galoisSumAction_invariant_mul₂ (hX : X.IsFrobeniusLevelData) (i : X.DeP → Fin n → X.Wk) (b : X.A)
    (hb : ∀ de : X.DeP, X.act de b = b) (a : X.A) :
    X.galoisSumAction i (b * a) = fun c => b * X.galoisSumAction i a c := by
  have hfin := finite_scalingGalois X hX
  classical
  let _ := Fintype.ofFinite X.DeP
  funext c
  unfold galoisSumAction
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun de _ => ?_
  rw [map_mul, hb de, mul_assoc]

def GaloisSumActionLinear (hX : X.IsFrobeniusLevelData) (i : X.DeP → Fin n → X.Wk) : X.A →ₗ[X.Wk] (Fin n → X.A) where
  toFun a := X.galoisSumAction i a
  map_add' a b := by
    have hfin := finite_scalingGalois X hX
    classical
    let _ := Fintype.ofFinite X.DeP
    funext c
    simp only [galoisSumAction, Pi.add_apply, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib, map_add,
      add_mul]
  map_smul' r a := by
    have hfin := finite_scalingGalois X hX
    classical
    let _ := Fintype.ofFinite X.DeP
    funext c
    simp only [galoisSumAction, Pi.smul_apply, finsum_eq_sum_of_fintype, RingHom.id_apply, Algebra.smul_def,
      Finset.mul_sum, map_mul, AlgEquiv.commutes, mul_assoc]

theorem act_Dy_mul_y_pow (hX : X.IsFrobeniusLevelData) (de : X.LevelGaloisGroup) (D : Polynomial X.Wk) (j : ℕ) :
    X.act de (X.EvalAtCoordinate D * X.Dt.y ^ j) = X.EvalAtCoordinate D * X.Dt.y ^ j := by
  obtain ⟨hκ, hmax, hpk, hfin, hchar, hp, hF1, hyu, hsiW, hsiy, hsimod, hredW, hker, hfd, hgal, hff, hD0, hD0c, hrange, hact, hhist, hcard⟩ := hX
  have e : X.EvalAtCoordinate D = Polynomial.aeval X.Dt.y D := by
    unfold EvalAtCoordinate; exact Polynomial.eval_map_algebraMap D X.Dt.y
  rw [map_mul, map_pow, (hact de).1, e]
  congr 1
  have := Polynomial.aeval_algHom_apply (X.act de : X.A →ₐ[X.Wk] X.A) X.Dt.y D
  simp only [AlgEquiv.coe_toAlgHom, (hact de).1] at this
  exact this.symm

end FrobeniusLevelData
end Hzk
end G
end PadicSections
