import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FibreFrobeniusTrace.IteratedEndomorphism
import Gln.AnabelianGeometry.Foundations.Algebra.FibreFrobeniusTrace.TraceMatrix
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.PolynomialDegree
import Gln.AnabelianGeometry.Foundations.Algebra.FiniteGeneration.FiniteGeneratingSet
import Gln.AnabelianGeometry.Foundations.Algebra.DerivativeUnit.Main
import Gln.AnabelianGeometry.Foundations.Algebra.WittLift.Congruence
import Gln.AnabelianGeometry.Foundations.TraceFormula.FibreTrace.FixedPointTrace

noncomputable section

namespace PadicSections
namespace G
namespace AlgebraMapIterate

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfTrD GeoOfTrT FibPtsFib FibPtsFib2 TeichmuellerIterate

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q κ : ℕ) (Fs : Finset k)
  (Fb : Polynomial (Polynomial k))

theorem alg_eq (r : WittLevelRing om q κ) : algebraMap (WittLevelRing om q κ) (LevelAdjoinRootRing om q κ Fs Fb) r =
    AdjoinRoot.of _ (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) (C r)) := by
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply,
    IsScalarTower.algebraMap_apply (WittLevelRing om q κ) (WittLevelRing om q κ)[X] (A0k om q κ Fs), Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]

theorem sIter_alg (si : LevelAdjoinRootRing om q κ Fs Fb →+* LevelAdjoinRootRing om q κ Fs Fb) (hsi : IsFrobeniusLift om q κ Fs Fb si)
    (n : ℕ) (r : WittLevelRing om q κ) :
    sIter si n (algebraMap (WittLevelRing om q κ) _ r) = algebraMap (WittLevelRing om q κ) _ r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change si (sIter si n _) = _
    rw [ih, hsi.1]

theorem sIter_y (si : LevelAdjoinRootRing om q κ Fs Fb →+* LevelAdjoinRootRing om q κ Fs Fb) (hsi : IsFrobeniusLift om q κ Fs Fb si)
    (n : ℕ) : sIter si n (yk om q κ Fs Fb) = yk om q κ Fs Fb ^ (q ^ n) := by
  induction n with
  | zero => simp [sIter]
  | succ n ih =>
    change si (sIter si n _) = _
    rw [ih, map_pow, hsi.2.1, ← pow_mul, pow_succ, mul_comm q]

theorem fibreSpecialization_yk (j : ℕ) (ev : A0k om (q ^ j) κ Fs →+* WittLevelRing om (q ^ j) κ) (z : WittLevelRing om (q ^ j) κ)
    (hz : ev (yA _ _) = z) :
    fibreSpecialization (ev.comp (i0 om q j κ Fs)) (LevelPolynomialLift om q κ Fs Fb) (yk om q κ Fs Fb) =
      algebraMap (WittLevelRing om (q ^ j) κ) _ z := by
  have h1 : yk om q κ Fs Fb = AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) (yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) := rfl
  have h0 : i0 om q j κ Fs (yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) =
      yA (WittLevelRing om (q ^ j) κ) (TeichmullerLiftedPoints om (q ^ j) κ Fs) := by
    rw [i0_alg, Polynomial.map_X]
  rw [h1, fibreSpecialization_of, RingHom.comp_apply, h0, hz]

theorem hsig (j : ℕ) (ev : A0k om (q ^ j) κ Fs →+* WittLevelRing om (q ^ j) κ) (z : WittLevelRing om (q ^ j) κ)
    (hz : ev (yA _ _) = z) (n : ℕ) (hzn : z ^ (q ^ n) = z)
    (si : LevelAdjoinRootRing om q κ Fs Fb →+* LevelAdjoinRootRing om q κ Fs Fb) (hsi : IsFrobeniusLift om q κ Fs Fb si)
    (c : A0k om q κ Fs) :
    fibreSpecialization (ev.comp (i0 om q j κ Fs)) (LevelPolynomialLift om q κ Fs Fb) (sIter si n (AdjoinRoot.of _ c)) =
      fibreSpecialization (ev.comp (i0 om q j κ Fs)) (LevelPolynomialLift om q κ Fs Fb) (AdjoinRoot.of _ c) := by
  have key : ((fibreSpecialization (ev.comp (i0 om q j κ Fs)) (LevelPolynomialLift om q κ Fs Fb)).comp
      ((sIter si n).comp (AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb)))) =
      (fibreSpecialization (ev.comp (i0 om q j κ Fs)) (LevelPolynomialLift om q κ Fs Fb)).comp (AdjoinRoot.of _) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers
      (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a) : (WittLevelRing om q κ)[X]))
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply]
      rw [← alg_eq, sIter_alg om q κ Fs Fb si hsi]
    · simp only [RingHom.comp_apply]
      have hyk : AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) X) =
          yk om q κ Fs Fb := rfl
      rw [hyk, sIter_y om q κ Fs Fb si hsi, map_pow, fibreSpecialization_yk om q κ Fs Fb j ev z hz, ← map_pow, hzn]
  exact congrArg (fun g => g c) key

theorem q_pow {p : ℕ} [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p] (q : ℕ)
    (hq : q = Nat.card k) : ∃ F0 : ℕ, 1 ≤ F0 ∧ q = p ^ F0 := by
  classical
  have := Fintype.ofFinite k
  obtain ⟨F0, hpp, hcard⟩ := FiniteField.card k p
  exact ⟨F0, F0.pos, by rw [hq, Nat.card_eq_fintype_card, hcard]⟩

end AlgebraMapIterate
end G
end PadicSections
