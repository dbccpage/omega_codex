import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Construction
import Gln.AnabelianGeometry.Foundations.Algebra.TruncatedWittLifts.SimpleRootUniqueness
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftAxioms.FrobeniusLiftPower

noncomputable section

namespace PadicSections
namespace G
namespace BlkA2

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel Classical

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) {q : ℕ} [NeZero q]
  {Fs : Finset k} {Fb : Polynomial (Polynomial k)} (hf : Facts om q Fs Fb) (κ : ℕ)
  (D0 : PsiSemilinearData.Dat (A0k om q κ Fs) q)
  (hc : ∀ r, D0.si (algebraMap (WittLevelRing om q κ)[X] (A0 (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) (C r)) =
    algebraMap (WittLevelRing om q κ)[X] (A0 (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) (C r))
  (hy : D0.si (yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) = yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) ^ q)

omit [NeZero q] in
include hc hy in
theorem si_comp_adjoinRoot_of : (LevelFrobeniusLiftData om hf κ).si.comp (AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb)) =
    (AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb)).comp D0.si := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a) : (WittLevelRing om q κ)[X]))
  apply Polynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply]
    rw [hc]
    exact Dk_si_algebraMap om hf κ r
  · simp only [RingHom.comp_apply]
    rw [hy, map_pow]
    exact (Classical.choose_spec (hf.1 κ)).1.2.1

omit [NeZero q] in
include hc hy in
theorem modTwoSections_frobenius_adjoinRoot_of (a : A0k om q κ Fs) :
    (LevelFrobeniusLiftData om hf κ).si (AdjoinRoot.of _ a) = AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) (D0.si a) :=
  RingHom.congr_fun (si_comp_adjoinRoot_of om hf κ D0 hc hy) a

include hc hy in
theorem psi_of (hD : D0.y = yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) (a : A0k om q κ Fs) :
    PsiSemilinearData.psi (LevelFrobeniusLiftData om hf κ) (AdjoinRoot.of _ a) = AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) (PsiSemilinearData.psi D0 a) := by
  have key : (Equiv.ofBijective _ (LevelFrobeniusLiftData om hf κ).dec).symm (AdjoinRoot.of _ a) =
      fun i => AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) ((Equiv.ofBijective _ D0.dec).symm a i) := by
    rw [Equiv.symm_apply_eq]
    have ha := (Equiv.ofBijective _ D0.dec).apply_symm_apply a
    conv_lhs => rw [← ha]
    simp only [Equiv.ofBijective_apply, map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [modTwoSections_frobenius_adjoinRoot_of om hf κ D0 hc hy]
    congr 2
    rw [hD]
    rfl
  unfold PsiSemilinearData.psi
  rw [key]

end BlkA2
end G
end PadicSections
