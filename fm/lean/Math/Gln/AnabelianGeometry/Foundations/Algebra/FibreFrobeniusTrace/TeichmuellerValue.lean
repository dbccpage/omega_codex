import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FibreFrobeniusTrace.RingMaps

noncomputable section

namespace PadicSections
namespace G
namespace FibPtsVal

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfTrD GeoOfTrT FibPtsW FibPtsW2 FibPtsW3 FibPtsFib
  TeichmuellerIterate AlgebraMapIterate FibPtsChi FibPtsChi2 Classical

section T
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p] (om : TeichmullerMapData k p)
  (Q F : ℕ) (hQ : Q = p ^ F)

include hQ in
theorem tQ_mul_of_pow_eq_self (x y : AlgebraicClosure k) (hx : x ^ Q = x) (hy : y ^ Q = y) :
    tQ om Q (x * y) = tQ om Q x * tQ om Q y := by
  have hxy : (x * y) ^ Q = x * y := by rw [mul_pow, hx, hy]
  rw [FibPtsChi.tQ_eq_of_mem_WF om Q _ (teichmuller_mem_of_pow_eq_self om Q F hQ _ hxy), FibPtsChi.tQ_eq_of_mem_WF om Q _ (teichmuller_mem_of_pow_eq_self om Q F hQ _ hx),
    FibPtsChi.tQ_eq_of_mem_WF om Q _ (teichmuller_mem_of_pow_eq_self om Q F hQ _ hy)]
  apply Subtype.ext
  exact om.mul x y

include hQ in
theorem tQ_pow_of_pow_eq_self (x : AlgebraicClosure k) (hx : x ^ Q = x) (m : ℕ) :
    tQ om Q (x ^ m) = tQ om Q x ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, FibPtsChi.tQ_eq_of_mem_WF om Q 1 (teichmuller_mem_of_pow_eq_self om Q F hQ 1 (one_pow Q))]
    apply Subtype.ext
    exact WResF.teichmullerMap_one₆ om
  | succ m ih =>
    have hxm : (x ^ m) ^ Q = x ^ m := by rw [← pow_mul, mul_comm, pow_mul, hx]
    rw [pow_succ, tQ_mul_of_pow_eq_self om Q F hQ _ _ hxm hx, ih, pow_succ]

include hQ in
theorem tQ_prod_of_pow_eq_self {I : Type} [Fintype I] (x : I → AlgebraicClosure k) (hx : ∀ i, x i ^ Q = x i) :
    tQ om Q (∏ i, x i) = ∏ i, tQ om Q (x i) := by
  classical
  have key : ∀ s : Finset I, (∏ i ∈ s, x i) ^ Q = ∏ i ∈ s, x i ∧
      tQ om Q (∏ i ∈ s, x i) = ∏ i ∈ s, tQ om Q (x i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simp, ?_⟩
      rw [Finset.prod_empty, Finset.prod_empty, FibPtsChi.tQ_eq_of_mem_WF om Q 1 (teichmuller_mem_of_pow_eq_self om Q F hQ 1 (one_pow Q))]
      apply Subtype.ext
      exact WResF.teichmullerMap_one₆ om
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      refine ⟨by rw [mul_pow, hx a, ih.1], ?_⟩
      rw [tQ_mul_of_pow_eq_self om Q F hQ _ _ (hx a) ih.1, ih.2]
  exact (key Finset.univ).2

end T

section V
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]
  (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om) (q : ℕ) [NeZero q] (hq : q = Nat.card k) (n : ℕ)
  (F2 : ℕ) (hQ2 : q ^ (2 * n) = p ^ F2) (κ : ℕ) (hκ : 1 ≤ κ) (Fs : Finset k)
  (Fb : Polynomial (Polynomial k))

theorem teich_eq (a : WittLevelRing om (q ^ (2 * n)) κ) :
    teich om hadd (q ^ (2 * n)) F2 hQ2 κ hκ a =
      Ideal.Quotient.mk _ (tQ om (q ^ (2 * n)) (truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ a)) := by
  rw [FibPtsChi.tQ_eq_of_mem_WF om _ _ (teichmuller_mem_of_pow_eq_self om _ F2 hQ2 _ (truncatedWittResidueMap_pow_eq_self om hadd _ F2 hQ2 κ hκ a))]
  rfl

variable (ev : A0k om (q ^ (2 * n)) κ Fs →+* WittLevelRing om (q ^ (2 * n)) κ) (z : WittLevelRing om (q ^ (2 * n)) κ)
  (hz1 : ev (yA _ _) = z) (hz2 : ∀ r, ev (algebraMap _ (A0k om (q ^ (2 * n)) κ Fs) (C r)) = r)

include hq hz1 hz2 in
theorem val_eq (hF2 : 1 ≤ F2) {I : Type} [Fintype I] (hP : I → MvPolynomial (Fin 3) k)
    (hf : Facts om q Fs Fb) (w : List (I → Fin q))
    (x : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))) →ₐ[WittLevelRing om (q ^ (2 * n)) κ]
      WittLevelRing om (q ^ (2 * n)) κ) :
    x (fibreSpecialization (ev.comp (i0 om q (2 * n) κ Fs)) (LevelPolynomialLift om q κ Fs Fb) (bw hP hf κ w)) =
      Ideal.Quotient.mk _ (tQ om (q ^ (2 * n))
        ((Psi om hadd q n F2 hQ2 κ hκ Fs Fb ev x
          (hk om q κ Fs Fb (∏ i, hP i ^ ModelConstruction.xw w i))) ^ (q ^ (κ - 1)))) := by
  obtain ⟨F0, hF0, hq0⟩ := q_pow (p := p) k q hq
  set χ := Psi om hadd q n F2 hQ2 κ hκ Fs Fb ev x with hχ
  have hbw : bw hP hf κ w = ∏ i, (hk om q κ Fs Fb (hP i) ^ (q ^ (κ - 1))) ^ ModelConstruction.xw w i := rfl
  have hstd := Psi_std om hadd q hq n F2 hQ2 κ hκ Fs Fb ev z hz1 hz2 x
  have hrd := LiftedPolynomialReduction.reductionOfLiftedPolynomial_holds p k (AlgebraicClosure k) om q κ Fs Fb _ _ χ rfl rfl hstd
  have hres : ∀ a : LevelAdjoinRootRing om q κ Fs Fb,
      truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ (x (fibreSpecialization (ev.comp (i0 om q (2 * n) κ Fs)) (LevelPolynomialLift om q κ Fs Fb) a)) =
        χ a := fun a => rfl
  have hpow : ∀ a : LevelAdjoinRootRing om q κ Fs Fb,
      (x (fibreSpecialization (ev.comp (i0 om q (2 * n) κ Fs)) (LevelPolynomialLift om q κ Fs Fb) a)) ^ (q ^ (κ - 1)) =
        Ideal.Quotient.mk _ (tQ om (q ^ (2 * n)) (χ a ^ (q ^ (κ - 1)))) := by
    intro a
    have e : q ^ (κ - 1) = (p ^ F0) ^ (κ - 1) := by rw [hq0]
    have hχa : χ a ^ (q ^ (2 * n)) = χ a := by
      rw [← hres]; exact truncatedWittResidueMap_pow_eq_self om hadd _ F2 hQ2 κ hκ _
    rw [e, teich_pow om hadd _ F2 hQ2 κ hF2 hκ _ F0 hF0, teich_eq, hres, ← e,
      tQ_pow_of_pow_eq_self om _ F2 hQ2 _ hχa, map_pow]
  have hχ' : ∀ a : LevelAdjoinRootRing om q κ Fs Fb, χ a ^ (q ^ (2 * n)) = χ a := by
    intro a
    rw [← hres]; exact truncatedWittResidueMap_pow_eq_self om hadd _ F2 hQ2 κ hκ _
  have hmem : ∀ a : LevelAdjoinRootRing om q κ Fs Fb, (χ a ^ (q ^ (κ - 1))) ^ (q ^ (2 * n)) = χ a ^ (q ^ (κ - 1)) := by
    intro a
    rw [← pow_mul, Nat.mul_comm (q ^ (κ - 1)) (q ^ (2 * n)), pow_mul, hχ' a]
  have step1 : x (fibreSpecialization (ev.comp (i0 om q (2 * n) κ Fs)) (LevelPolynomialLift om q κ Fs Fb) (bw hP hf κ w)) =
      ∏ i, (x (fibreSpecialization (ev.comp (i0 om q (2 * n) κ Fs)) (LevelPolynomialLift om q κ Fs Fb) (hk om q κ Fs Fb (hP i))) ^
        (q ^ (κ - 1))) ^ ModelConstruction.xw w i := by
    rw [hbw]
    simp only [map_prod, map_pow]
  have hmem2 : ∀ a : LevelAdjoinRootRing om q κ Fs Fb, ∀ e : ℕ,
      ((χ a ^ (q ^ (κ - 1))) ^ e) ^ (q ^ (2 * n)) = (χ a ^ (q ^ (κ - 1))) ^ e := by
    intro a e
    rw [← pow_mul, Nat.mul_comm e (q ^ (2 * n)), pow_mul, hmem]
  have step2 : ∀ a : LevelAdjoinRootRing om q κ Fs Fb, ∀ e : ℕ,
      (Ideal.Quotient.mk (Ideal.span {(p : TeichmullerWittSubring k om (q ^ (2 * n))) ^ κ})
        (tQ om (q ^ (2 * n)) (χ a ^ (q ^ (κ - 1))))) ^ e =
      Ideal.Quotient.mk _ (tQ om (q ^ (2 * n)) ((χ a ^ (q ^ (κ - 1))) ^ e)) := by
    intro a e
    rw [tQ_pow_of_pow_eq_self om _ F2 hQ2 _ (hmem a), map_pow]
  rw [step1]
  simp only [hpow, step2]
  rw [← map_prod, ← tQ_prod_of_pow_eq_self om _ F2 hQ2 _ (fun i => hmem2 _ _)]
  congr 2
  rw [hrd (∏ i, hP i ^ ModelConstruction.xw w i), map_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [map_pow, ← hrd (hP i), ← pow_mul, ← pow_mul, Nat.mul_comm]
end V

end FibPtsVal
end G
end PadicSections
