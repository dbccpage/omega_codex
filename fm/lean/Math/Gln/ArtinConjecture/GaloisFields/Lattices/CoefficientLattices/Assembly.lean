import Gln.ArtinConjecture.GaloisFields.Lattices.CoefficientLattices.LatticeIsomorphism
import Gln.ArtinConjecture.GaloisFields.Lattices.CoefficientLattices.StableLattice
set_option autoImplicit false
open NumberField Matrix ArtinSoluble ArtinSoluble.Z ArtinGalois.Z ArtinGalois.ZZ
open scoped Classical
noncomputable section
namespace ArtinGalois.CoefficientLatticeShape

theorem lattice_stable : CoefficientModuleStable := by
  intro J D W0 g x hx
  have key : ArtinGalois.Fam.WeylModuleTensorSpan (ArtinGalois.Fam.WFb W0) ≤ (ArtinGalois.Fam.WeylModuleTensorSpan (ArtinGalois.Fam.WFb W0)).comap (ArtinGalois.Fam.WeylModulePadicRepresentation (ArtinGalois.Fam.WFb W0) g) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, hf, rfl⟩
    show ArtinGalois.Fam.WeylModulePadicRepresentation (ArtinGalois.Fam.WFb W0) g (PiTensorProduct.tprod _ f) ∈ ArtinGalois.Fam.WeylModuleTensorSpan (ArtinGalois.Fam.WFb W0)
    have e : ArtinGalois.Fam.WeylModulePadicRepresentation (ArtinGalois.Fam.WFb W0) g (PiTensorProduct.tprod _ f) =
        PiTensorProduct.tprod _ (fun i => (ArtinGalois.Fam.WFb W0 i.tau).ξ (ArtinGalois.Fam.embeddingFactorHom D i g) (f i)) :=
      PiTensorProduct.map_tprod _ _
    rw [e]
    exact Submodule.subset_span ⟨_, fun i => (ArtinGalois.Fam.WFb W0 i.tau).stab _ _ (hf i), rfl⟩
  exact key hx

def hwB (J : ArtinGalois.Fam.Base) (D : ArtinGalois.Fam.Datum J) (i : Fin D.N) : ℤ :=
  (J.κ : ℤ) * ((J.b : ℤ) - i.val) + (i.val + 1) - ((D.N : ℤ) + 1) / 2

def WeylDualHighestWeight : Prop := ∀ (J : ArtinGalois.Fam.Base) (D : ArtinGalois.Fam.Datum J) (W0 : ArtinGalois.Fam.BasicWeightData D),
  ∃ (d : ℕ) (β0 : Module.Basis (Fin d) (PadicAlgCl J.p) W0.S)
    (ξ ξθ : GL (Fin D.N) ℂ_[J.p] →* Matrix (Fin d) (Fin d) ℂ_[J.p]),
    IsHighestWeightRep₂ (hwB J D) ξ ∧ IsHighestWeightRep₂ (hwB J D) ξθ ∧
    ∀ (h : GL (Fin D.N) (PadicAlgCl J.p)) (a j : Fin d),
      ((β0.repr ⟨W0.ξ h (β0 j), W0.stab h _ (β0 j).2⟩ a : PadicAlgCl J.p) : ℂ_[J.p]) =
        ξ (Matrix.GeneralLinearGroup.map (algebraMap (PadicAlgCl J.p) ℂ_[J.p]) h)⁻¹ j a ∧
      ((β0.repr ⟨W0.ξ (ArtinGalois.Fam.inverseTransposeHom₄ h) (β0 j), W0.stab _ _ (β0 j).2⟩ a : PadicAlgCl J.p) : ℂ_[J.p]) =
        ξθ (Matrix.GeneralLinearGroup.map (algebraMap (PadicAlgCl J.p) ℂ_[J.p]) h)⁻¹ j a

def FacEmb : Prop := ∀ (J : ArtinGalois.Fam.Base) (B : Base J.p) (D : ArtinGalois.Fam.Datum J), FitsZ B →
  ∃ (φ : ArtinGalois.Fam.Fac D ≃ (D.K →+* ℂ)) (e : (D.K →+* ℂ) → FiniteAdeles₈ D.K →+* ℂ_[J.p]),
    (∀ σ, Continuous (e σ) ∧ ∀ x : D.K, e σ (algebraMap D.K (FiniteAdeles₈ D.K) x) = B.ι (σ x)) ∧
    ∀ (i : ArtinGalois.Fam.Fac D) (g : FiniteAdelicGeneralLinear₂ D.K D.N),
      Matrix.GeneralLinearGroup.map (e (φ i)) g = Matrix.GeneralLinearGroup.map (algebraMap (PadicAlgCl J.p) ℂ_[J.p])
        (Matrix.GeneralLinearGroup.map i.2.1 (ArtinGalois.Fam.pPart D g i.1))

def TensorLatticeShapeOfFactors : Prop := WeylDualHighestWeight → FacEmb → TensorLatticeShape

theorem latFM_of_highestWeight_schur_descent (hLI : LatticeBasisLinearIndependent) (hW : WeylDualHighestWeight) (hF : FacEmb) (hA : TensorLatticeShapeOfFactors) (hE : AdelicEmbeddingExtensionUnique) (hH : HighestWeightUniquePadic)
    (hS : SchurU) (hD : IntertwinerIntegralDescent) : ArtinGalois.ZZ.CommensurableLatticeOfWeights :=
  latFM_of_latD2_of_latIso (coefficientLatticeBasisExists_of_stable_of_shape hLI lattice_stable (hA hW hF)) (latIso_of hE hH hS hD)

end ArtinGalois.CoefficientLatticeShape
