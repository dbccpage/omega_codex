import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DworkTrace.Part02

noncomputable section

namespace PadicSections
namespace G
namespace BlkA3

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel Classical

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) {q : ℕ} [NeZero q]
  {Fs : Finset k} {Fb : Polynomial (Polynomial k)} (hf : Facts om q Fs Fb) (κ : ℕ)
  (D0 : PsiSemilinearData.Dat (A0k om q κ Fs) q)
  (hc : ∀ r, D0.si (algebraMap (WittLevelRing om q κ)[X] (A0 (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) (C r)) =
    algebraMap (WittLevelRing om q κ)[X] (A0 (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) (C r))
  (hy : D0.si (yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) = yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) ^ q)

omit [NeZero q] in
include hc hy in
theorem si_eq_of_root_congr_pow (hpk : (p : LevelAdjoinRootRing om q κ Fs Fb) ^ κ = 0)
    (hu : IsUnit (aeval (AdjoinRoot.root (LevelPolynomialLift om q κ Fs Fb)) (derivative (LevelPolynomialLift om q κ Fs Fb))))
    (si' : LevelAdjoinRootRing om q κ Fs Fb →+* LevelAdjoinRootRing om q κ Fs Fb)
    (hs1 : ∀ a, si' (AdjoinRoot.of _ a) = AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) (D0.si a))
    (hs2 : ∃ b, si' (AdjoinRoot.root _) - AdjoinRoot.root (LevelPolynomialLift om q κ Fs Fb) ^ q = p * b) :
    (LevelFrobeniusLiftData om hf κ).si = si' := by
  have hc' : si'.comp (AdjoinRoot.of _) = (AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb)).comp D0.si :=
    RingHom.ext hs1
  have hcomp := BlkA2.si_comp_adjoinRoot_of om hf κ D0 hc hy
  apply AdjoinRoot.ringHom_ext
  · rw [hcomp, hc']
  · have e1 : (LevelPolynomialLift om q κ Fs Fb).eval₂ ((AdjoinRoot.of _).comp D0.si) (si' (AdjoinRoot.root _)) = 0 := by
      rw [← hc', ← Polynomial.hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
    have e2 : (LevelPolynomialLift om q κ Fs Fb).eval₂ ((AdjoinRoot.of _).comp D0.si)
        ((LevelFrobeniusLiftData om hf κ).si (AdjoinRoot.root _)) = 0 := by
      rw [← hcomp, ← Polynomial.hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
    have hu' : IsUnit ((derivative (LevelPolynomialLift om q κ Fs Fb)).eval₂ ((AdjoinRoot.of _).comp D0.si)
        (si' (AdjoinRoot.root _))) := by
      rw [← hc', ← Polynomial.hom_eval₂]
      exact hu.map si'
    have hn : IsNilpotent ((LevelFrobeniusLiftData om hf κ).si (AdjoinRoot.root _) - si' (AdjoinRoot.root (LevelPolynomialLift om q κ Fs Fb))) := by
      obtain ⟨b1, hb1⟩ := (Classical.choose_spec (hf.1 κ)).1.2.2
      obtain ⟨b2, hb2⟩ := hs2
      have e : (LevelFrobeniusLiftData om hf κ).si (AdjoinRoot.root _) - si' (AdjoinRoot.root (LevelPolynomialLift om q κ Fs Fb)) =
          (p : LevelAdjoinRootRing om q κ Fs Fb) * (b1 - b2) := by
        change si' (levelAdjoinedRoot om q κ Fs Fb) - levelAdjoinedRoot om q κ Fs Fb ^ q = _ at hb2
        change (Classical.choose (hf.1 κ)) (levelAdjoinedRoot om q κ Fs Fb) - si' (levelAdjoinedRoot om q κ Fs Fb) = _
        rw [mul_sub, ← hb1, ← hb2]
        ring
      rw [e]
      exact Commute.isNilpotent_mul_right (Commute.all _ _) ⟨κ, hpk⟩
    exact (ReductionUniqueRoot.uniq_root _ _ _ _ e1 e2 hu' hn).symm

include hc hy in
theorem iter_of (hD : D0.y = yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) (n : ℕ) (a : A0k om q κ Fs) :
    (PsiSemilinearData.psi (LevelFrobeniusLiftData om hf κ))^[n] (AdjoinRoot.of _ a) =
      AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) ((PsiSemilinearData.psi D0)^[n] a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, BlkA2.psi_of om hf κ D0 hc hy hD, ih]

omit [NeZero q] in
theorem filtration_decomposition_eq (N : ℕ) (m : Fin Fb.natDegree → LevelAdjoinRootRing om q κ Fs Fb)
    (hm : ∀ l, m l = levelAdjoinedRoot om q κ Fs Fb ^ (l : ℕ)) :
    LevelAlgebraFiltration om q κ Fs Fb N = ⨆ l, (PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) N).map
      ((LinearMap.toSpanSingleton (A0k om q κ Fs) (LevelAdjoinRootRing om q κ Fs Fb) (m l)).restrictScalars (WittLevelRing om q κ)) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨c, hc, l, hl, rfl⟩
    refine Submodule.mem_iSup_of_mem ⟨l, hl⟩ ⟨c, hc, ?_⟩
    simp only [LinearMap.coe_restrictScalars, LinearMap.toSpanSingleton_apply, hm, Algebra.smul_def]
    rfl
  · refine iSup_le fun l => ?_
    rintro _ ⟨c, hc, rfl⟩
    refine Submodule.subset_span ⟨c, hc, l, l.2, ?_⟩
    simp only [LinearMap.coe_restrictScalars, LinearMap.toSpanSingleton_apply, hm, Algebra.smul_def]
    rfl

end BlkA3
end G
end PadicSections
