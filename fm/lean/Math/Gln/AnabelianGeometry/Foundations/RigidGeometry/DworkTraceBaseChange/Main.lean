import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DworkTraceBaseChange.PsiOperator
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DworkTraceBaseChange.Trace
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DworkTraceBaseChange.Injectivity
import Gln.AnabelianGeometry.Foundations.Algebra.TruncatedWittLifts.BaseChange
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusContraction.LinearMap

noncomputable section

namespace PadicSections
namespace G
namespace BaseChangeMain

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfTrD Classical

theorem i0_alg {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q j κ : ℕ)
    (Fs : Finset k) (g : (WittLevelRing om q κ)[X]) :
    i0 om q j κ Fs (algebraMap _ (A0k om q κ Fs) g) =
      algebraMap _ (A0k om (q ^ j) κ Fs) (g.map (iR om q j κ)) := by
  unfold i0
  rw [IsLocalization.Away.lift_eq]
  rfl

theorem main {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] (om : TeichmullerMapData k p)
    (q : ℕ) [NeZero q] (hq : q = Nat.card k) (n κ f : ℕ) (Fs : Finset k) (hκ : 1 ≤ κ)
    (hqf : q ^ n = p ^ f) [NeZero (p ^ f)]
    (D0 : PsiSemilinearData.Dat (A0k om q κ Fs) q)
    (h0C : ∀ r, D0.si (algebraMap (WittLevelRing om q κ)[X] (A0 (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) (C r)) = algebraMap (WittLevelRing om q κ)[X] (A0 (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) (C r))
    (h0si : D0.si (yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) = yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) ^ (q))
    (h0y : D0.y = yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs))
    (D2 : PsiSemilinearData.Dat (A0k om (q ^ (2 * n)) κ Fs) (p ^ f))
    (h2C : ∀ r, D2.si (algebraMap (WittLevelRing om (q ^ (2 * n)) κ)[X] (A0k om (q ^ (2 * n)) κ Fs) (C r)) = algebraMap (WittLevelRing om (q ^ (2 * n)) κ)[X] (A0k om (q ^ (2 * n)) κ Fs) (C r))
    (h2si : D2.si (yA _ _) = yA _ _ ^ (p ^ f)) (h2y : D2.y = yA _ _)
    (a : A0k om q κ Fs) (N : ℕ) (φ : Module.End (WittLevelRing om q κ) (A0k om q κ Fs))
    (hφdef : ∀ c, φ c = (PsiSemilinearData.psi D0)^[n] (a * c))
    (hφ : ∀ c ∈ PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) N, φ c ∈ PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) N) :
    ∃ φ' : Module.End (WittLevelRing om (q ^ (2 * n)) κ) (A0k om (q ^ (2 * n)) κ Fs),
      (∀ c, φ' c = PsiSemilinearData.psi D2 (i0 om q (2 * n) κ Fs a * c)) ∧
    ∃ hφ' : ∀ c ∈ PoleOrderFiltrationStep (WittLevelRing om (q ^ (2 * n)) κ) (TeichmullerLiftedPoints om (q ^ (2 * n)) κ Fs) N,
        φ' c ∈ PoleOrderFiltrationStep (WittLevelRing om (q ^ (2 * n)) κ) (TeichmullerLiftedPoints om (q ^ (2 * n)) κ Fs) N,
      iR om q (2 * n) κ (LinearMap.trace (WittLevelRing om q κ) (PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) N) (φ.restrict hφ)) =
        LinearMap.trace (WittLevelRing om (q ^ (2 * n)) κ) (PoleOrderFiltrationStep (WittLevelRing om (q ^ (2 * n)) κ) (TeichmullerLiftedPoints om (q ^ (2 * n)) κ Fs) N)
          (φ'.restrict hφ') := by
  let φ' : Module.End (WittLevelRing om (q ^ (2 * n)) κ) (A0k om (q ^ (2 * n)) κ Fs) :=
    (PsiLinearMap.psiL D2 h2C) ∘ₗ LinearMap.mulLeft _ (i0 om q (2 * n) κ Fs a)
  refine ⟨φ', fun c => rfl, ?_⟩
  have hinj := TeichmullerLiftBaseChange.injOn om q hq (2 * n) κ hκ Fs
  have hY := TeichmullerLiftBaseChange.Yk_pow_eq_image om q hq (2 * n) κ Fs
  have hcard : (TeichmullerLiftedPoints om (q ^ (2 * n)) κ Fs).card = (TeichmullerLiftedPoints om q κ Fs).card := by
    rw [hY, Finset.card_image_of_injOn hinj]
  have hiC : ∀ r, i0 om q (2 * n) κ Fs (algebraMap _ (A0k om q κ Fs) (C r)) =
      algebraMap _ (A0k om (q ^ (2 * n)) κ Fs) (C (iR om q (2 * n) κ r)) := by
    intro r; rw [i0_alg, map_C]
  have hiy : i0 om q (2 * n) κ Fs (yA _ _) = yA _ _ := by
    show i0 om q (2 * n) κ Fs (algebraMap _ _ X) = _
    rw [i0_alg, map_X]
  have hiE : i0 om q (2 * n) κ Fs (algebraMap _ (A0k om q κ Fs) (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a))) =
      algebraMap _ (A0k om (q ^ (2 * n)) κ Fs) (X * ∏ a ∈ TeichmullerLiftedPoints om (q ^ (2 * n)) κ Fs, (X - C a)) := by
    rw [i0_alg]
    have := RedFiltB.map_EE_eq_EE_image (iR om q (2 * n) κ) (TeichmullerLiftedPoints om q κ Fs) hinj
    rw [← hY] at this
    exact congrArg _ this
  have hym : ∀ m : ℕ, (D0.si ^ m) (yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) = yA _ _ ^ (q ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih, map_pow, h0si, ← pow_mul, pow_succ,
        Nat.mul_comm]
  have hsi : ∀ x, D2.si (i0 om q (2 * n) κ Fs x) = i0 om q (2 * n) κ Fs ((D0.si ^ n) x) := by
    have : D2.si.comp (i0 om q (2 * n) κ Fs) = (i0 om q (2 * n) κ Fs).comp (D0.si ^ n) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a)))
      apply Polynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply]
        rw [hiC, h2C, RingHom.coe_pow, Function.iterate_fixed (h0C r), hiC]
      · simp only [RingHom.comp_apply]
        have e1 : (algebraMap _ (A0k om q κ Fs) X) = yA _ _ := rfl
        have e2 : (algebraMap _ (A0k om (q ^ (2 * n)) κ Fs) X) = yA _ _ := rfl
        rw [e1, hiy, h2si, hym, map_pow, hiy, hqf]
    intro x
    exact congrArg (fun g : A0k om q κ Fs →+* A0k om (q ^ (2 * n)) κ Fs => g x) this
  have hc : ∀ x, φ' (i0 om q (2 * n) κ Fs x) = i0 om q (2 * n) κ Fs (φ x) := by
    intro x
    show PsiSemilinearData.psi D2 (i0 om q (2 * n) κ Fs a * i0 om q (2 * n) κ Fs x) = _
    rw [← map_mul (i0 om q (2 * n) κ Fs) a x, hφdef]
    refine PsiSumBaseChange.psi_base D0 D2 _ n hqf ?_ hsi ?_ (a * x)
    · rw [h0y, h0si]
    · rw [h0y, h2y, hiy]
  exact RestrictedTraceBaseChange.tr_base (iR om q (2 * n) κ) (TeichmullerLiftedPoints om q κ Fs) (TeichmullerLiftedPoints om (q ^ (2 * n)) κ Fs) hcard
    (i0 om q (2 * n) κ Fs) hiC hiE hiy N φ φ' hc hφ

theorem base_holds : PadicSections.G.GeoOfTrT.Base := by
  intro p _ k _ _ _ om _ q _ hq n κ f Fs _ hκ hqf _ _ D0 h0C h0si h0y D2 h2C h2si h2y a N φ hφdef hφ
  exact main om q hq n κ f Fs hκ hqf D0 h0C h0si h0y D2 h2C h2si h2y a N φ hφdef hφ

end BaseChangeMain
end G
end PadicSections
