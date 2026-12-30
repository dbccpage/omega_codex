import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.DiscreteValuationExtension.GaussExtension
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.DiscreteValuationExtension.AlgebraicallyClosedResidue
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.TraitExistence
open IsLocalRing

theorem exists_enlarge (V M : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field M]
    (i : ResidueField V →+* M) :
    ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsDiscreteValuationRing W) (g : V →+* W) (_ : IsLocalHom g)
      (j : M →+* ResidueField W), Function.Injective g ∧ ∀ x, j (i x) = ResidueField.map g x := by
  classical
  letI : Algebra (ResidueField V) M := i.toAlgebra
  haveI : FaithfulSMul (ResidueField V) M := (faithfulSMul_iff_algebraMap_injective _ _).2 i.injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (ResidueField V) M
  obtain ⟨W1, _, _, _, g1, _, x, g1i, xi⟩ := exists_gauss V s
  obtain ⟨W, _, _, _, g2, g2i, hg2, hac⟩ := exists_algClosed W1
  haveI := hg2
  haveI := hac
  let g : V →+* W := g2.comp g1
  let E := ResidueField W
  let ev : MvPolynomial s (ResidueField V) →+* E :=
    MvPolynomial.eval₂Hom (ResidueField.map g) fun t => residue W (g2 (x t))
  have evi : Function.Injective ev := by
    have : ev = (ResidueField.map g2).comp (MvPolynomial.eval₂Hom (ResidueField.map g1) fun t => residue W1 (x t)) := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun t => ?_)
      · simp only [ev, g, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, ResidueField.map_comp]
      · simp only [ev, MvPolynomial.eval₂Hom_X', RingHom.comp_apply, ResidueField.map_residue]
    rw [this]; exact (ResidueField.map g2).injective.comp xi
  let R := Algebra.adjoin (ResidueField V) (Set.range ((↑) : s → M))
  let eR : MvPolynomial s (ResidueField V) ≃ₐ[ResidueField V] R := hs.1.aevalEquiv
  let θ : R →+* E := ev.comp eR.symm.toRingHom
  have θi : Function.Injective θ := evi.comp eR.symm.injective
  letI : Algebra R E := θ.toAlgebra
  haveI : Module.IsTorsionFree R E := Module.isTorsionFree_iff_algebraMap_injective.2 θi
  haveI : Module.IsTorsionFree R M := Module.isTorsionFree_iff_algebraMap_injective.2 Subtype.val_injective
  haveI : Algebra.IsAlgebraic R M := hs.isAlgebraic
  let j0 : M →ₐ[R] E := IsAlgClosed.lift
  refine ⟨W, inferInstance, inferInstance, inferInstance, g, inferInstance, j0.toRingHom, g2i.comp g1i, fun c => ?_⟩
  have h1 : i c = algebraMap R M (algebraMap (ResidueField V) R c) := rfl
  have h2 : algebraMap R E (algebraMap (ResidueField V) R c) = ev (MvPolynomial.C c) := by
    change ev (eR.symm (algebraMap (ResidueField V) R c)) = _
    rw [AlgEquiv.commutes]; rfl
  change j0 (i c) = _
  rw [h1, j0.commutes, h2]
  simp [ev, MvPolynomial.eval₂Hom_C]

end ArtinAllFieldsProofs.TraitExistence
