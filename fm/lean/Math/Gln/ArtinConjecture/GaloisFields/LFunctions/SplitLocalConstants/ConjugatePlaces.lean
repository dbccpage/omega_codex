import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.ArtinConjecture.GaloisFields.Statements.HermitianSpaces.RootNumberVanishing
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.AdelicAutomorphisms
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicAvatar.AdelicConjugation

open scoped Classical Topology
open NumberField IsDedekindDomain LocalCorrespondence ArtinGalois.AutZ
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SplitTateLocalConstantDuality
variable {K : Type} [Field K] [NumberField K]

def adeleSingle₂ (w : RamanujanSelberg.Pl K) (y : (lf w).K) : RamanujanSelberg.Ad K :=
  ((0, RestrictedProduct.single (fun u : RamanujanSelberg.Pl K => HeightOneSpectrum.adicCompletionIntegers K u) w y) : InfiniteAdeles₂ K × FiniteAdeles₇ K)

theorem locId_eq (w : RamanujanSelberg.Pl K) (y : (w.adicCompletion K)ˣ) :
    ((locId w y : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K) = 1 + adeleSingle₂ w ((y : w.adicCompletion K) - 1) := by
  unfold ArtinGalois.AutZ.locId
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one]
  simp [RamanujanSelberg.finitePlaceEmbedding, RamanujanSelberg.emb, RamanujanSelberg.blockScalarDiagonal, adeleSingle₂]
  refine congrArg ((1 : RamanujanSelberg.Ad K) + ·) ?_
  show ((0 : InfiniteAdeles₂ K), RestrictedProduct.single (fun u : RamanujanSelberg.Pl K => u.adicCompletionIntegers K) w _) -
    ((0 : InfiniteAdeles₂ K), RestrictedProduct.single (fun u : RamanujanSelberg.Pl K => u.adicCompletionIntegers K) w _) = _
  exact Prod.ext (sub_self _) (RestrictedProduct.single_sub _ _ _ _).symm

theorem place_map (hc : ∀ v : InfinitePlace K, v.IsComplex) (c : K ≃+* K) (c2 : ∀ x, c (c x) = x)
    {w w' : RamanujanSelberg.Pl K} (h : Carries c.toRingHom w w') :
    ∃ (i : RamanujanSelberg.Ad K ≃+* RamanujanSelberg.Ad K) (φ : w.adicCompletion K ≃+* w'.adicCompletion K), AdExt c i ∧
      (∀ y, i (i (adeleSingle₂ w y)) = adeleSingle₂ w y) ∧ Continuous φ ∧ (∀ y, ‖φ y‖ = ‖y‖) ∧
      (∀ x : K, φ (algebraMap K _ x) = algebraMap K _ (c x)) ∧
      ∀ y, i (adeleSingle₂ w y) = adeleSingle₂ w' (φ y) := by
  obtain ⟨i, hi⟩ := CharacterNormComposite.adExt_exists hc c c2
  obtain ⟨f, hf, hf2, -⟩ := LocalIdeleConjugation.exists_fin hi
  have hfa : (f : AutomorphicRepresentationsGL.FiniteAdeles₄ K → AutomorphicRepresentationsGL.FiniteAdeles₄ K) = AutomorphicRepresentationsGL.afH c :=
    AutomorphicRepresentationsGL.ring_ext hf.1 AutomorphicRepresentationsGL.continuous_finiteAdeleTransport fun x => (hf.2 x).trans (AutomorphicRepresentationsGL.finiteAdeleTransport_algebraMap (σ := c) x).symm
  have hinv : ∀ y, i (i (adeleSingle₂ w y)) = adeleSingle₂ w y := fun y => by
    have h1 : (i (adeleSingle₂ w y)).1 = 0 := LocalIdeleConjugation.fin_to_inf hi _
    have h2 : i (adeleSingle₂ w y) = LocalIdeleConjugation.mkA 0 (f (adeleSingle₂ w y).2) := Prod.ext h1 (hf2 _)
    rw [h2]
    refine Prod.ext (LocalIdeleConjugation.fin_to_inf hi _) ((hf2 _).trans ?_)
    exact LocalIdeleConjugation.isFiniteAdeleExtension_invol hf c2 _
  have ho : AutomorphicRepresentationsGL.Over c w w' := h
  obtain rfl := ho.eq
  refine ⟨i, AutomorphicRepresentationsGL.completionTransportEquiv c w', hi, hinv, AutomorphicRepresentationsGL.continuous_completionTransportEquiv w', AutomorphicRepresentationsGL.norm_completionTransportEquiv w', AutomorphicRepresentationsGL.completionTransportEquiv_toV w', fun y => ?_⟩
  refine Prod.ext (LocalIdeleConjugation.fin_to_inf hi _) ((hf2 _).trans ?_)
  rw [hfa]
  refine AutomorphicRepresentationsGL.ext_ev fun u => ?_
  rw [AutomorphicRepresentationsGL.ev_finiteAdeleTransport]
  show AutomorphicRepresentationsGL.completionTransportEquiv c u (RestrictedProduct.single (fun u : RamanujanSelberg.Pl K => u.adicCompletionIntegers K) (AutomorphicRepresentationsGL.plE c w') y _)
    = RestrictedProduct.single (fun u : RamanujanSelberg.Pl K => u.adicCompletionIntegers K) w' (AutomorphicRepresentationsGL.completionTransportEquiv c w' y) u
  by_cases e : u = w'
  · subst e
    rw [RestrictedProduct.single_eq_same, RestrictedProduct.single_eq_same]
  · rw [RestrictedProduct.single_eq_of_ne _ _ e,
      RestrictedProduct.single_eq_of_ne _ _ ((AutomorphicRepresentationsGL.plE c).injective.ne e), map_zero]

end ArtinGaloisProofs.SplitTateLocalConstantDuality
