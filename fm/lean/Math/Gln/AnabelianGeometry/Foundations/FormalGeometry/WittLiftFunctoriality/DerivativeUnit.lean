import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.LiftEvaluation
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.HenselRoot
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftFunctoriality.TeichmullerExtensionality

noncomputable section

namespace PadicSections
namespace G
namespace ModelInclusionFrobeniusLift

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q κ : ℕ)
  (Fs : Finset k) (Fb : Polynomial (Polynomial k))

theorem map_liftedPolynomial {L : Type} [CommRing L] [Algebra k L] (φ : A0k om q κ Fs →+* L) (yL : L)
    (hc : ∀ a : k, φ (algebraMap (WittLevelRing om q κ)[X] _ (C (Ideal.Quotient.mk _ (tk om q a)))) =
      algebraMap k L a)
    (hy : φ (yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) = yL) :
    (LevelPolynomialLift om q κ Fs Fb).map φ = Fb.map (aeval yL).toRingHom := by
  rw [LevelPolynomialLift, Polynomial.sum, Polynomial.map_sum]
  conv_rhs => rw [Fb.as_sum_support, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_monomial, map_monomial, LiftedModelHomExt.lift_eval om q κ Fs φ yL hc hy]
  rfl

theorem same_hom {S L : Type} [CommRing S] [Field L] (N : ℕ) (hN : (p : S) ^ N = 0) (ρ : S →+* L)
    (hker : ∀ b, ρ b = 0 ↔ b ∈ Ideal.span {(p : S)}) (ξ ζ : LevelAdjoinRootRing om q κ Fs Fb →+* S)
    (hof : ξ.comp (AdjoinRoot.of _) = ζ.comp (AdjoinRoot.of _))
    (hρ : ρ (ξ (levelAdjoinedRoot om q κ Fs Fb)) = ρ (ζ (levelAdjoinedRoot om q κ Fs Fb)))
    (hu : IsUnit (((LevelPolynomialLift om q κ Fs Fb).map (AdjoinRoot.of _)).derivative.eval (levelAdjoinedRoot om q κ Fs Fb))) :
    ξ = ζ := by
  have hx : ∀ χ : LevelAdjoinRootRing om q κ Fs Fb →+* S,
      ((LevelPolynomialLift om q κ Fs Fb).map (χ.comp (AdjoinRoot.of _))).eval (χ (levelAdjoinedRoot om q κ Fs Fb)) = 0 := by
    intro χ
    rw [eval_map, ← Polynomial.hom_eval₂]
    have : (LevelPolynomialLift om q κ Fs Fb).eval₂ (AdjoinRoot.of _) (levelAdjoinedRoot om q κ Fs Fb) = 0 :=
      AdjoinRoot.eval₂_root _
    rw [this, map_zero]
  have hd : ((LevelPolynomialLift om q κ Fs Fb).map (ζ.comp (AdjoinRoot.of _))).derivative.eval
      (ζ (levelAdjoinedRoot om q κ Fs Fb)) =
      ζ (((LevelPolynomialLift om q κ Fs Fb).map (AdjoinRoot.of _)).derivative.eval (levelAdjoinedRoot om q κ Fs Fb)) := by
    rw [derivative_map, derivative_map, eval_map, eval_map, Polynomial.hom_eval₂]
  have heq : ζ (levelAdjoinedRoot om q κ Fs Fb) = ξ (levelAdjoinedRoot om q κ Fs Fb) :=
    ModelInclusionRootLifting.root_uniq p N hN ρ hker _ _ _ (hx ζ) (by rw [← hof]; exact hx ξ) hρ.symm
      (by rw [hd]; exact hu.map ζ)
  apply LiftedModelHomExt.wittLiftAlgebra_hom_ext
  · intro c; exact RingHom.congr_fun hof (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) (C c))
  · exact RingHom.congr_fun hof _
  · exact heq.symm

theorem reduction_frobeniusLift_eq_pow₂ [Finite k] [CharP k p] (hq : q = Nat.card k) {L : Type} [Field L] [Algebra k L]
    (rd : LevelAdjoinRootRing om q κ Fs Fb →+* L) (yL : L)
    (hc : ∀ a : k, rd (algebraMap (WittLevelRing om q κ) _ (Ideal.Quotient.mk _ (tk om q a))) = algebraMap k L a)
    (hy : rd (yk om q κ Fs Fb) = yL) (si : LevelAdjoinRootRing om q κ Fs Fb →+* LevelAdjoinRootRing om q κ Fs Fb)
    (hsi : IsFrobeniusLift om q κ Fs Fb si) (a : LevelAdjoinRootRing om q κ Fs Fb) : rd (si a) = rd a ^ q := by
  classical
  let _ := Fintype.ofFinite k
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  obtain ⟨f, -, hcard⟩ := FiniteField.card k p
  have hpf : q = p ^ (f : ℕ) := by rw [hq, ← Fintype.card_eq_nat_card, hcard]
  let fr := iterateFrobenius L p f
  have hfr : ∀ x : L, fr x = x ^ q := fun x => by rw [iterateFrobenius_def, hpf]
  have hRk : rd.comp (algebraMap (WittLevelRing om q κ) _) = fr.comp (rd.comp (algebraMap (WittLevelRing om q κ) _)) := by
    apply ModelInclusionHomEquality.hom_eq_Rk om hq κ
    intro a
    simp only [RingHom.comp_apply, hc, hfr, ← map_pow]
    rw [hq, ← Fintype.card_eq_nat_card, FiniteField.pow_card]
  have hh : rd.comp si = fr.comp rd := by
    apply LiftedModelHomExt.wittLiftAlgebra_hom_ext
    · intro c
      rw [RingHom.comp_apply, hsi.1 c]
      exact RingHom.congr_fun hRk c
    · rw [RingHom.comp_apply, hsi.2.1, map_pow, RingHom.comp_apply, hfr]
    · obtain ⟨b, hb⟩ := hsi.2.2
      rw [RingHom.comp_apply, RingHom.comp_apply, hfr, sub_eq_iff_eq_add.mp hb, map_add, map_mul,
        map_natCast, CharP.cast_eq_zero L p, zero_mul, zero_add, map_pow]
  have := RingHom.congr_fun hh a
  rw [RingHom.comp_apply, RingHom.comp_apply, hfr] at this
  exact this

theorem isUnit_derivative_eval_of_inverse {L : Type} [Field L] [Algebra k L] (N : ℕ) (hN : (p : LevelAdjoinRootRing om q κ Fs Fb) ^ N = 0)
    (rd : LevelAdjoinRootRing om q κ Fs Fb →+* L) (yL tL : L)
    (hc : ∀ a : k, rd (algebraMap (WittLevelRing om q κ) _ (Ideal.Quotient.mk _ (tk om q a))) = algebraMap k L a)
    (hy : rd (yk om q κ Fs Fb) = yL) (ht : rd (levelAdjoinedRoot om q κ Fs Fb) = tL)
    (hker : ∀ b, rd b = 0 ↔ b ∈ Ideal.span {(p : LevelAdjoinRootRing om q κ Fs Fb)})
    (u : L) (hur : u ∈ Set.range rd)
    (hu : u * (Fb.derivative.map (aeval yL).toRingHom).eval tL = 1) :
    IsUnit (((LevelPolynomialLift om q κ Fs Fb).map (AdjoinRoot.of _)).derivative.eval (levelAdjoinedRoot om q κ Fs Fb)) := by
  obtain ⟨v, hv⟩ := hur
  have hm := map_liftedPolynomial om q κ Fs Fb (rd.comp (AdjoinRoot.of _)) yL (fun a => hc a) hy
  have hr : rd (((LevelPolynomialLift om q κ Fs Fb).map (AdjoinRoot.of _)).derivative.eval (levelAdjoinedRoot om q κ Fs Fb)) =
      (Fb.derivative.map (aeval yL).toRingHom).eval tL := by
    rw [derivative_map, eval_map, Polynomial.hom_eval₂, ← eval_map, ← derivative_map, hm, ht,
      derivative_map]
  exact ModelInclusionRootLifting.unit_of p N hN rd hker _ v (by rw [hv, hr]; exact hu)

end ModelInclusionFrobeniusLift
end G
end PadicSections
