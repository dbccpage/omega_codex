import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.CoefficientLattice.TensorBasis
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix ArtinSoluble ArtinSoluble.Z ArtinGalois.Z ArtinGalois.ZZ
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoefficientLatticeEmbeddingPlaces
open DworkFamily.St (Ql)
open ArtinGalois.Fam

theorem repr_congr {J : ArtinGalois.Fam.Base} {D : Datum J} {W0 : BasicWeightData D} {d : ℕ}
    (β0 : Module.Basis (Fin d) (Ql J.p) W0.S) (x y : GL (Fin D.N) (Ql J.p)) (hxy : x = y) (j a : Fin d)
    (hx : W0.ξ x (β0 j) ∈ W0.S) (hy : W0.ξ y (β0 j) ∈ W0.S) :
    β0.repr ⟨W0.ξ x (β0 j), hx⟩ a = β0.repr ⟨W0.ξ y (β0 j), hy⟩ a := by
  subst hxy
  rfl

theorem tensorLatticeShapeOfFactors_holds₂ : ArtinGalois.CoefficientLatticeShape.TensorLatticeShapeOfFactors := by
  intro hW hF J B D W0 O nd β C hFit hβ hspan hC hInt
  obtain ⟨d, β0, ξ, ξθ, hH1, hH2, hmat⟩ := hW J D W0
  obtain ⟨φ, e, he, hmap⟩ := hF J B D hFit
  let _ : Fintype (Fac D) := Fintype.ofFinite _
  let bβ : Module.Basis (Fin nd) (Ql J.p) (WeylModuleTensorSpan (WFb W0)) := bOf hβ hspan
  let bT0 : Module.Basis (Fac D → Fin d) (Ql J.p) (WeylModuleTensorSpan (WFb W0)) := bOf (linearIndependent_tensorBasis β0) (tT_span β0)
  let eqv : (Fac D → Fin d) ≃ ((D.K →+* ℂ) → Fin d) := Equiv.arrowCongr φ (Equiv.refl _)
  let bT := bT0.reindex eqv
  let R : FiniteAdelicGeneralLinear₂ D.K D.N → (WeylModuleTensorSpan (WFb W0) →ₗ[Ql J.p] WeylModuleTensorSpan (WFb W0)) := fun g =>
    (WeylModulePadicRepresentation (WFb W0) (pPart D g)).restrict (ArtinGalois.CoefficientLatticeShape.lattice_stable J D W0 (pPart D g))
  have hCm : ∀ g, C g = LinearMap.toMatrix bβ bβ (R g) := by
    intro g
    ext a i
    rw [LinearMap.toMatrix_apply]
    have : R g (bβ i) = ∑ j, C g j i • bβ j := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simp only [R, LinearMap.coe_restrict_apply, bβ, bOf_apply, Submodule.coe_smul]
      exact hC g i
    rw [this, bβ.repr_sum_self]
  have hR0 : ∀ g τ', R g (bT0 τ') = ∑ τ : Fac D → Fin d, (∏ i, FactorMatrixCoordinate β0 (pPart D g) i (τ i) (τ' i)) • bT0 τ := by
    intro g τ'
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [R, LinearMap.coe_restrict_apply, bT0, bOf_apply, Submodule.coe_smul]
    exact rep_tT β0 (pPart D g) τ'
  have hsymm : ∀ u : (D.K →+* ℂ) → Fin d, eqv.symm u = fun i => u (φ i) := fun u => rfl
  have hMt : ∀ g u u', LinearMap.toMatrix bT bT (R g) u u' =
      ∏ σ, FactorMatrixCoordinate β0 (pPart D g) (φ.symm σ) (u σ) (u' σ) := by
    intro g u u'
    rw [LinearMap.toMatrix_apply, Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply, hsymm, hsymm, hR0, bT0.repr_sum_self]
    exact Fintype.prod_equiv φ (fun i => FactorMatrixCoordinate β0 (pPart D g) i (u (φ i)) (u' (φ i)))
      (fun σ => FactorMatrixCoordinate β0 (pPart D g) (φ.symm σ) (u σ) (u' σ)) (fun i => by simp only [Equiv.symm_apply_apply])
  have hMc : ∀ g i (a j : Fin d), ((FactorMatrixCoordinate β0 (pPart D g) i a j : Ql J.p) : ℂ_[J.p]) =
      (if i.Up then ξ else ξθ) (Matrix.GeneralLinearGroup.map (e (φ i)) g⁻¹) j a := by
    intro g i a j
    have h1 : Matrix.GeneralLinearGroup.map (e (φ i)) g⁻¹ =
        (Matrix.GeneralLinearGroup.map (algebraMap (PadicAlgCl J.p) ℂ_[J.p])
          (Matrix.GeneralLinearGroup.map i.2.1 (pPart D g i.1)))⁻¹ := by
      rw [map_inv, hmap i g]
    rw [h1]
    by_cases hu : i.Up
    · rw [if_pos hu]
      have hf : embeddingFactorHom D i (pPart D g) = Matrix.GeneralLinearGroup.map i.2.1 (pPart D g i.1) := by
        simp only [embeddingFactorHom, if_pos hu]
        rfl
      rw [← (hmat (Matrix.GeneralLinearGroup.map i.2.1 (pPart D g i.1)) a j).1]
      exact congrArg (fun t : Ql J.p => (t : ℂ_[J.p])) (repr_congr β0 _ _ hf j a _ _)
    · rw [if_neg hu]
      have hf : embeddingFactorHom D i (pPart D g) = inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map i.2.1 (pPart D g i.1)) := by
        simp only [embeddingFactorHom, if_neg hu]
        rfl
      rw [← (hmat (Matrix.GeneralLinearGroup.map i.2.1 (pPart D g i.1)) a j).2]
      exact congrArg (fun t : Ql J.p => (t : ℂ_[J.p])) (repr_congr β0 _ _ hf j a _ _)
  let ξ' : ∀ σ : D.K →+* ℂ, GL (Fin D.N) ℂ_[J.p] →* Matrix (Fin d) (Fin d) ℂ_[J.p] :=
    fun σ => if (φ.symm σ).Up then ξ else ξθ
  let alg := algebraMap (PadicAlgCl J.p) ℂ_[J.p]
  refine ⟨fun σ i j hij => ?_, fun g hg a b => hInt g hg a b, fun _ => d, ξ', e,
    (bβ.toMatrix bT).map alg, (bT.toMatrix bβ).map alg, fun σ => ?_, he, ?_, ?_, fun g => ?_⟩
  · show (J.κ : ℤ) * ((J.b : ℤ) - j.val) < (J.κ : ℤ) * ((J.b : ℤ) - i.val)
    have h1 : (i.val : ℤ) < j.val := by exact_mod_cast hij
    have h2 : (2 : ℤ) ≤ J.κ := by exact_mod_cast J.hκ
    nlinarith
  · show IsHighestWeightRep₂ (ArtinGalois.CoefficientLatticeShape.hwB J D) (ξ' σ)
    by_cases hu : (φ.symm σ).Up
    · simp only [ξ', if_pos hu]; exact hH1
    · simp only [ξ', if_neg hu]; exact hH2
  · rw [← Matrix.map_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [← Matrix.map_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.map_one _ (map_zero _) (map_one _)]
  · have e1 : C g = bβ.toMatrix bT * LinearMap.toMatrix bT bT (R g) * bT.toMatrix bβ := by
      rw [hCm g, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
    have e2 : (LinearMap.toMatrix bT bT (R g)).map alg = Matrix.of fun a b : (D.K →+* ℂ) → Fin d =>
        ∏ σ, ξ' σ (Matrix.GeneralLinearGroup.map (e σ) g⁻¹) (b σ) (a σ) := by
      ext u u'
      rw [Matrix.map_apply, hMt, Matrix.of_apply, map_prod]
      refine Finset.prod_congr rfl fun σ _ => ?_
      have := hMc g (φ.symm σ) (u σ) (u' σ)
      rw [Equiv.apply_symm_apply] at this
      exact this
    show (C g).map alg = _
    rw [e1, Matrix.map_mul, Matrix.map_mul, e2]

end ArtinGaloisProofs.CoefficientLatticeEmbeddingPlaces
