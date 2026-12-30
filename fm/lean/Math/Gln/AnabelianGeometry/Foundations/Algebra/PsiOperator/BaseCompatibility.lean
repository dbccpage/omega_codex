import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.ConstructionRings

noncomputable section

namespace PadicSections
namespace G
namespace PsiFc

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel

theorem psi_eq {A : Type} [CommRing A] {q : ℕ} [NeZero q] (D : PsiSemilinearData.Dat A q) (b : Fin q → A) :
    PsiSemilinearData.psi D (∑ i, D.si (b i) * D.y ^ (i : ℕ)) = b ⟨0, Nat.pos_of_ne_zero (NeZero.ne q)⟩ := by
  unfold PsiSemilinearData.psi
  have : (∑ i, D.si (b i) * D.y ^ (i : ℕ)) = (fun b : Fin q → A => ∑ i, D.si (b i) * D.y ^ (i : ℕ)) b := rfl
  rw [this, Equiv.ofBijective_symm_apply_apply]

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) {q : ℕ} [NeZero q]
  {Fs : Finset k} {Fb : Polynomial (Polynomial k)}

theorem modTwoSections_comp_adjoinRoot_of (hf : Facts om q Fs Fb) (κ : ℕ) (si0 : A0k om q κ Fs →+* A0k om q κ Fs)
    (hsy : si0 (yA _ _) = yA _ _ ^ q)
    (hsc : ∀ r : WittLevelRing om q κ, si0 (algebraMap (WittLevelRing om q κ)[X] _ (C r)) = algebraMap (WittLevelRing om q κ)[X] _ (C r)) :
    (LevelFrobeniusLiftData om hf κ).si.comp (AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb)) = (AdjoinRoot.of _).comp si0 := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a) : (WittLevelRing om q κ)[X]))
  apply Polynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply]
    rw [hsc]
    have e : AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) (C r)) =
        algebraMap (WittLevelRing om q κ) (LevelAdjoinRootRing om q κ Fs Fb) r := by
      rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply,
        IsScalarTower.algebraMap_apply (WittLevelRing om q κ) (WittLevelRing om q κ)[X] (A0k om q κ Fs)]
      rfl
    rw [e, Dk_si_algebraMap]
  · simp only [RingHom.comp_apply]
    have h1 := (Classical.choose_spec (hf.1 κ)).1.2.1
    have e : AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) X) =
      yk om q κ Fs Fb := rfl
    rw [e]
    show (Classical.choose (hf.1 κ)) (yk om q κ Fs Fb) = _
    rw [h1, ← e, ← map_pow]
    exact congrArg _ hsy.symm

theorem psi_of (hf : Facts om q Fs Fb) (κ : ℕ) (D0 : PsiSemilinearData.Dat (A0k om q κ Fs) q)
    (hy : D0.y = yA _ _)
    (hs : (LevelFrobeniusLiftData om hf κ).si.comp (AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb)) = (AdjoinRoot.of _).comp D0.si)
    (x : A0k om q κ Fs) :
    PsiSemilinearData.psi (LevelFrobeniusLiftData om hf κ) (AdjoinRoot.of _ x) = AdjoinRoot.of _ (PsiSemilinearData.psi D0 x) := by
  set b := (Equiv.ofBijective _ D0.dec).symm x with hb
  have hx : x = ∑ i, D0.si (b i) * D0.y ^ (i : ℕ) := by
    rw [hb]
    exact ((Equiv.ofBijective _ D0.dec).apply_symm_apply x).symm
  have hx' : AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) x =
      ∑ i, (LevelFrobeniusLiftData om hf κ).si (AdjoinRoot.of _ (b i)) * (LevelFrobeniusLiftData om hf κ).y ^ (i : ℕ) := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, hy]
    congr 1
    exact (RingHom.congr_fun hs (b i)).symm
  rw [hx', psi_eq, hx, psi_eq]

end PsiFc
end G
end PadicSections
