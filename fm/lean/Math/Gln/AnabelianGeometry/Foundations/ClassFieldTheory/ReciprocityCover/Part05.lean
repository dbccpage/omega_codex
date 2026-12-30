import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityCover.GaloisCoverDefs
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.StableRoot

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

theorem separableCoverNormEquivariant_holds : SeparableCoverNormEquivariant := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK et het hin he N hN
  letI := characterCoverAlgebra hN.1.1
  intro s b
  obtain ⟨hfd, hgal, -⟩ := hN.2 hN.1.1
  haveI := hfd
  haveI := hgal
  have hst := hN.1.2.1
  have halg : ∀ c : constantExtensionSubfield p K, ((algebraMap (constantExtensionSubfield p K) N c : N) : Cl K) = (c : Cl K) := fun c => by
    show ((Subfield.inclusion hN.1.1 c : N) : Cl K) = (c : Cl K)
    unfold Subfield.inclusion
    rw [RingHom.codRestrict_apply]
    rfl
  let rs : GK K → N ≃+* N := fun t =>
    { toFun := fun w => ⟨t (w : Cl K), hst t w w.2⟩
      invFun := fun w => ⟨t.symm (w : Cl K), hst t.symm w w.2⟩
      left_inv := fun w => Subtype.ext (t.symm_apply_apply (w : Cl K))
      right_inv := fun w => Subtype.ext (t.apply_symm_apply (w : Cl K))
      map_mul' := fun a b => Subtype.ext (map_mul t (a : Cl K) (b : Cl K))
      map_add' := fun a b => Subtype.ext (map_add t (a : Cl K) (b : Cl K)) }
  have hrs : ∀ t (w : N), ((rs t w : N) : Cl K) = t (w : Cl K) := fun _ _ => rfl
  have hrsi : ∀ t (w : N), (((rs t).symm w : N) : Cl K) = t.symm (w : Cl K) := fun _ _ => rfl
  let cs : GK K → (N ≃ₐ[constantExtensionSubfield p K] N) → (N ≃ₐ[constantExtensionSubfield p K] N) := fun t τ =>
    AlgEquiv.ofRingEquiv (f := (rs t).trans (τ.toRingEquiv.trans (rs t).symm)) (fun c => by
      apply Subtype.ext
      have e1 : rs t (algebraMap (constantExtensionSubfield p K) N c) =
          algebraMap (constantExtensionSubfield p K) N ⟨t (c : Cl K), frobeniusQuotientMemConstantExt_stable t c c.2⟩ := by
        apply Subtype.ext; rw [hrs, halg, halg]
      show (((rs t).symm (τ (rs t (algebraMap (constantExtensionSubfield p K) N c))) : N) : Cl K) = _
      rw [e1, τ.commutes, hrsi, halg, halg]
      exact t.symm_apply_apply _)
  have hcs : ∀ t τ (w : N), ((cs t τ w : N) : Cl K) = t.symm ((τ (rs t w) : N) : Cl K) :=
    fun _ _ _ => rfl
  let E : (N ≃ₐ[constantExtensionSubfield p K] N) ≃ (N ≃ₐ[constantExtensionSubfield p K] N) :=
    { toFun := cs s
      invFun := cs s.symm
      left_inv := fun τ => by
        ext w
        have h1 : rs s (rs s.symm w) = w :=
          Subtype.ext (by rw [hrs, hrs]; exact s.apply_symm_apply _)
        rw [hcs, AlgEquiv.symm_symm, hcs, s.apply_symm_apply, h1]
      right_inv := fun τ => by
        ext w
        have h1 : rs s.symm (rs s w) = w :=
          Subtype.ext (by rw [hrs, hrs]; exact s.symm_apply_apply _)
        rw [hcs, hcs, AlgEquiv.symm_symm, s.symm_apply_apply, h1] }
  have hnorm : ∀ x : N, ((Algebra.norm (constantExtensionSubfield p K) x : constantExtensionSubfield p K) : Cl K) =
      ∏ τ : N ≃ₐ[constantExtensionSubfield p K] N, ((τ x : N) : Cl K) := fun x => by
    rw [← halg, Algebra.norm_eq_prod_automorphisms]
    exact SubmonoidClass.coe_finsetProd _ _
  rw [hnorm, hnorm, map_prod]
  refine (Fintype.prod_equiv E.symm _ _ fun τ => ?_).symm
  show s ((τ b : N) : Cl K) = ((cs s.symm τ ⟨s (b : Cl K), hst s b b.2⟩ : N) : Cl K)
  have h1 : rs s.symm ⟨s (b : Cl K), hst s b b.2⟩ = b :=
    Subtype.ext (by rw [hrs]; exact s.symm_apply_apply _)
  rw [hcs, AlgEquiv.symm_symm, h1]

end FunctionFieldLFunctionRoots
end G
end PadicSections
