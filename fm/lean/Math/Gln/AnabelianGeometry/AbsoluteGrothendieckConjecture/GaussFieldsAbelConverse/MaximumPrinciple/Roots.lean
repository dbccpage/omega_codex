import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.MaximumPrinciple.IsometricExtension

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

open Polynomial
open scoped IntermediateField

theorem exists_root_eq_aeval_of_minpoly_root {A CC : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field CC]
    [IsAlgClosed CC] [Algebra A CC] (hinj : Function.Injective (algebraMap A CC))
    (F Z : A[X]) (x : CC) (hF : F.Monic) (hFx : aeval x F = 0) (hzi : IsIntegral A (aeval x Z))
    (w : CC) (hw : aeval w (minpoly A (aeval x Z)) = 0) :
    ∃ x', aeval x' F = 0 ∧ w = aeval x' Z := by
  haveI : FaithfulSMul A CC := (faithfulSMul_iff_algebraMap_injective A CC).2 hinj
  letI : Algebra (FractionRing A) CC := FractionRing.liftAlgebra A CC
  set Q := FractionRing A
  set z := aeval x Z
  have hxi : IsIntegral A x := ⟨F, hF, hFx⟩
  have hmq : minpoly Q z = (minpoly A z).map (algebraMap A Q) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' (K := Q) hzi
  have hzQ : IsIntegral Q z := hzi.tower_top
  have hxQ : IsIntegral Q x := hxi.tower_top
  have hmem : w ∈ (minpoly Q z).aroots CC :=
    mem_aroots.2 ⟨minpoly.ne_zero hzQ, by rw [hmq, aeval_map_algebraMap]; exact hw⟩
  let ψ : Q⟮z⟯ →ₐ[Q] CC := (IntermediateField.algHomAdjoinIntegralEquiv Q hzQ).symm ⟨w, hmem⟩
  have hψ : ψ (IntermediateField.AdjoinSimple.gen Q z) = w :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen Q hzQ ⟨w, hmem⟩
  set A' := algebraicClosure Q CC
  have hle : Q⟮z⟯ ≤ A' :=
    IntermediateField.adjoin_simple_le_iff.2 (mem_algebraicClosure_iff.2 hzQ.isAlgebraic)
  let j : Q⟮z⟯ →+* A' := (IntermediateField.inclusion hle).toRingHom
  have hi : ∀ a : A', ∃ q : (Q⟮z⟯)[X], q ≠ 0 ∧ q.eval₂ j a = 0 := by
    intro a
    obtain ⟨q, hq0, hq⟩ := mem_algebraicClosure_iff.1 a.2
    refine ⟨q.map (algebraMap Q Q⟮z⟯),
      (Polynomial.map_ne_zero_iff (algebraMap Q Q⟮z⟯).injective).2 hq0, ?_⟩
    apply Subtype.val_injective
    rw [eval₂_map]
    have h1 := Polynomial.hom_eval₂ q (j.comp (algebraMap Q Q⟮z⟯)) (algebraMap A' CC) a
    have h2 : (algebraMap A' CC).comp (j.comp (algebraMap Q Q⟮z⟯)) = algebraMap Q CC := by
      ext; rfl
    rw [h2] at h1
    change algebraMap A' CC _ = algebraMap A' CC 0
    rw [h1, map_zero]; rw [aeval_def] at hq; exact hq
  obtain ⟨τ, hτ⟩ := exists_ringHom_extension_of_algebraic₂ j hi ψ.toRingHom
  let ι : A →+* A' := (algebraMap Q A').comp (algebraMap A Q)
  have hcι : (algebraMap A' CC).comp ι = algebraMap A CC := by
    ext a; exact (IsScalarTower.algebraMap_apply A Q CC a).symm
  have hτι : τ.comp ι = algebraMap A CC := by
    ext a
    have h := hτ (algebraMap Q Q⟮z⟯ (algebraMap A Q a))
    change τ (j (algebraMap Q Q⟮z⟯ (algebraMap A Q a))) = _
    rw [h]
    change ψ (algebraMap Q Q⟮z⟯ (algebraMap A Q a)) = _
    rw [ψ.commutes]; exact (IsScalarTower.algebraMap_apply A Q CC a).symm
  let xa : A' := ⟨x, mem_algebraicClosure_iff.2 hxQ.isAlgebraic⟩
  have hev : ∀ P : A[X], ((P.eval₂ ι xa : A') : CC) = aeval x P := fun P => by
    have h := Polynomial.hom_eval₂ P ι (algebraMap A' CC) xa
    rw [hcι] at h
    exact h
  have hZ : Z.eval₂ ι xa = j (IntermediateField.AdjoinSimple.gen Q z) :=
    Subtype.val_injective (hev Z)
  have hF0 : F.eval₂ ι xa = 0 := Subtype.val_injective (by rw [hev F, hFx]; rfl)
  refine ⟨τ xa, ?_, ?_⟩
  · rw [aeval_def, ← hτι, ← Polynomial.hom_eval₂, hF0, map_zero]
  · rw [aeval_def, ← hτι, ← Polynomial.hom_eval₂, hZ, hτ]; exact hψ.symm

end AbsoluteGrothendieck.GaussFieldAbelConverse.Mx

end
