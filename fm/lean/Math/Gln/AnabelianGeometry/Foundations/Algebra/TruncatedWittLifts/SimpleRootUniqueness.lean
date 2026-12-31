import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftAxioms.Statements

noncomputable section

namespace PadicSections
namespace G
namespace ReductionUniqueRoot

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

theorem uniq_root {A B : Type} [CommRing A] [CommRing B] (F : A[X]) (g : A →+* B) (x x' : B)
    (hx : F.eval₂ g x = 0) (hx' : F.eval₂ g x' = 0) (hu : IsUnit ((derivative F).eval₂ g x))
    (hn : IsNilpotent (x' - x)) : x = x' := by
  obtain ⟨c, hc⟩ := binomExpansion (F.map g) x (x' - x)
  rw [add_sub_cancel, eval_map, eval_map, hx, hx', derivative_map, eval_map, zero_add] at hc
  have hU : IsUnit ((derivative F).eval₂ g x + c * (x' - x)) :=
    ((Commute.all c (x' - x)).isNilpotent_mul_left hn).isUnit_add_left_of_commute hu (Commute.all _ _)
  have h0 : (x' - x) * ((derivative F).eval₂ g x + c * (x' - x)) = 0 := by
    rw [hc]; ring
  have := hU.mul_left_eq_zero.mp h0
  exact (sub_eq_zero.mp this).symm

theorem redsi_holds : PadicSections.G.GeoOfAxPl.ReductionCommutesFrobeniusLift := by
  intro p _ k _ _ _ om q _ _ Fs Fb _ hu hf κ r hr a
  change r (Classical.choose (hf.1 (κ + 1)) a) = Classical.choose (hf.1 κ) (r a)
  obtain ⟨⟨hc1, hy1, b1, hb1⟩, -⟩ := Classical.choose_spec (hf.1 (κ + 1))
  obtain ⟨⟨hc0, hy0, b0, hb0⟩, -⟩ := Classical.choose_spec (hf.1 κ)
  set s1 := Classical.choose (hf.1 (κ + 1))
  set s0 := Classical.choose (hf.1 κ)
  obtain ⟨hrc, hry, hrt⟩ := hr
  have hof : (r.comp s1).comp (AdjoinRoot.of (LevelPolynomialLift om q (κ + 1) Fs Fb)) =
      (s0.comp r).comp (AdjoinRoot.of (LevelPolynomialLift om q (κ + 1) Fs Fb)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers
      (X * ∏ a ∈ TeichmullerLiftedPoints om q (κ + 1) Fs, (X - C a) : (WittLevelRing om q (κ + 1))[X]))
    apply Polynomial.ringHom_ext
    · intro c
      have e : (AdjoinRoot.of (LevelPolynomialLift om q (κ + 1) Fs Fb))
          (algebraMap (WittLevelRing om q (κ + 1))[X] (A0k om q (κ + 1) Fs) (C c)) =
          algebraMap (WittLevelRing om q (κ + 1)) (LevelAdjoinRootRing om q (κ + 1) Fs Fb) c := rfl
      simp only [RingHom.comp_apply]
      rw [e, hc1, hrc, hc0]
    · simp only [RingHom.comp_apply]
      change r (s1 (yk om q (κ + 1) Fs Fb)) = s0 (r (yk om q (κ + 1) Fs Fb))
      rw [hy1, map_pow, hry, hy0]
  have hth : (r.comp s1) (AdjoinRoot.root _) = (s0.comp r) (AdjoinRoot.root _) := by
    apply uniq_root (LevelPolynomialLift om q (κ + 1) Fs Fb) ((r.comp s1).comp (AdjoinRoot.of _))
    · rw [← Polynomial.hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
    · rw [hof, ← Polynomial.hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
    · rw [← Polynomial.hom_eval₂]
      have := (hu (κ + 1)).map (r.comp s1)
      rwa [Polynomial.aeval_def, AdjoinRoot.algebraMap_eq] at this
    · have e1 : (r.comp s1) (AdjoinRoot.root _) =
          levelAdjoinedRoot om q κ Fs Fb ^ q + (p : LevelAdjoinRootRing om q κ Fs Fb) * r b1 := by
        change r (s1 (levelAdjoinedRoot om q (κ + 1) Fs Fb)) = _
        rw [sub_eq_iff_eq_add'.mp hb1, map_add, map_mul, map_pow, hrt, map_natCast]
      have e0 : (s0.comp r) (AdjoinRoot.root _) =
          levelAdjoinedRoot om q κ Fs Fb ^ q + (p : LevelAdjoinRootRing om q κ Fs Fb) * b0 := by
        change s0 (r (levelAdjoinedRoot om q (κ + 1) Fs Fb)) = _
        rw [hrt, sub_eq_iff_eq_add'.mp hb0]
      rw [e0, e1, add_sub_add_left_eq_sub, ← mul_sub,
        show (p : LevelAdjoinRootRing om q κ Fs Fb) * (b0 - r b1) = (b0 - r b1) * p from mul_comm _ _]
      refine (Commute.all _ _).isNilpotent_mul_left ⟨κ, ?_⟩
      rw [← map_natCast (algebraMap (WittLevelRing om q κ) (LevelAdjoinRootRing om q κ Fs Fb)), ← map_pow,
        ← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : ConstructionWittRing om q) ^ κ})), ← map_pow,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
  exact RingHom.congr_fun (AdjoinRoot.ringHom_ext hof hth) a

end ReductionUniqueRoot
end G
end PadicSections
