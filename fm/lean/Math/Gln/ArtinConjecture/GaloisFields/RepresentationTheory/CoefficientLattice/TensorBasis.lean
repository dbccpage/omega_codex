import Gln.ArtinConjecture.GaloisFields.Lattices.CoefficientLattices.Assembly
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoefficientLatticeEmbeddingPlaces
open DworkFamily.St (Ql)
open ArtinGalois.Fam

def bOf {K M ι : Type} [Field K] [AddCommGroup M] [Module K M] {v : ι → M} (hv : LinearIndependent K v)
    {P : Submodule K M} (h : Submodule.span K (Set.range v) = P) : Module.Basis ι K P :=
  (Module.Basis.span hv).map (LinearEquiv.ofEq _ _ h)

theorem bOf_apply {K M ι : Type} [Field K] [AddCommGroup M] [Module K M] {v : ι → M} (hv : LinearIndependent K v)
    {P : Submodule K M} (h : Submodule.span K (Set.range v) = P) (i : ι) : (bOf hv h i : M) = v i := by
  simp [bOf, Module.Basis.span_apply]

section tens
variable {J : ArtinGalois.Fam.Base} {D : Datum J} {W0 : BasicWeightData D} {d : ℕ} (β0 : Module.Basis (Fin d) (Ql J.p) W0.S)

abbrev VQ' (W0 : BasicWeightData D) : Type := PiTensorProduct (Ql J.p) (fun _ : Fac D => TensorPowerDetModel (Ql J.p) D.N W0.m)

abbrev tp (W0 : BasicWeightData D) : MultilinearMap (Ql J.p) (fun _ : Fac D => TensorPowerDetModel (Ql J.p) D.N W0.m) (VQ' W0) :=
  PiTensorProduct.tprod (Ql J.p)

def tT (τ : Fac D → Fin d) : AmbientWeightTensorSpace (WFb W0) :=
  tp W0 (fun i : Fac D => ((β0 (τ i) : W0.S) : TensorPowerDetModel (Ql J.p) D.N W0.m))

theorem tT_mem (τ : Fac D → Fin d) : tT β0 τ ∈ WeylModuleTensorSpan (WFb W0) :=
  Submodule.subset_span ⟨fun i : Fac D => ((β0 (τ i) : W0.S) : TensorPowerDetModel (Ql J.p) D.N W0.m), fun i => (β0 (τ i)).2, rfl⟩

variable [Fintype (Fac D)]

theorem tprod_expand (c : Fac D → Fin d → Ql J.p) :
    tp W0 (fun i : Fac D => ∑ a, c i a • ((β0 a : W0.S) : TensorPowerDetModel (Ql J.p) D.N W0.m)) =
      ∑ τ : Fac D → Fin d, (∏ i, c i (τ i)) • tT β0 τ := by
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [MultilinearMap.map_smul_univ]
  rfl

theorem linearIndependent_tensorBasis : LinearIndependent (Ql J.p) (tT β0 (D := D)) := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective W0.S.subtype (Submodule.ker_subtype _)
  let G : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql J.p] PiTensorProduct (Ql J.p) (fun _ : Fac D => W0.S) :=
    (PiTensorProduct.map (s := fun _ : Fac D => TensorPowerDetModel (Ql J.p) D.N W0.m) (fun _ => g) : VQ' W0 →ₗ[Ql J.p] _)
  refine LinearIndependent.of_comp G ?_
  have key : ∀ τ, G (tT β0 τ) = Basis.piTensorProduct (fun _ : Fac D => β0) τ := by
    intro τ
    rw [Basis.piTensorProduct_apply]
    have h1 : G (tT β0 τ) = PiTensorProduct.tprod (Ql J.p)
        (fun i : Fac D => g ((β0 (τ i) : W0.S) : TensorPowerDetModel (Ql J.p) D.N W0.m)) :=
      PiTensorProduct.map_tprod _ _
    rw [h1]
    congr 1
    funext i
    exact DFunLike.congr_fun hg (β0 (τ i))
  have : G ∘ tT β0 = Basis.piTensorProduct (fun _ : Fac D => β0) := funext key
  rw [this]
  exact Module.Basis.linearIndependent _

theorem tT_span : Submodule.span (Ql J.p) (Set.range (tT β0 (D := D))) = WeylModuleTensorSpan (WFb W0) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨τ, rfl⟩
    exact tT_mem β0 τ
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, hf, rfl⟩
    let f' : Fac D → TensorPowerDetModel (Ql J.p) D.N W0.m := f
    have hf' : ∀ i, f' i ∈ W0.S := hf
    have e : ∀ i, f' i = ∑ a, β0.repr ⟨f' i, hf' i⟩ a • ((β0 a : W0.S) : TensorPowerDetModel (Ql J.p) D.N W0.m) := by
      intro i
      have := congrArg Subtype.val (β0.sum_repr ⟨f' i, hf' i⟩)
      rw [Submodule.coe_sum] at this
      exact this.symm
    have e2 : PiTensorProduct.tprod (Ql J.p) f =
        tp W0 (fun i : Fac D => ∑ a, β0.repr ⟨f' i, hf' i⟩ a • ((β0 a : W0.S) : TensorPowerDetModel (Ql J.p) D.N W0.m)) := by
      show tp W0 f' = _
      congr 1
      funext i
      exact e i
    rw [SetLike.mem_coe, e2, tprod_expand]
    exact Submodule.sum_mem _ fun τ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨τ, rfl⟩)

def FactorMatrixCoordinate (g : PadicGeneralLinearProduct D) (i : Fac D) (a j : Fin d) : Ql J.p :=
  β0.repr ⟨W0.ξ (embeddingFactorHom D i g) (β0 j), W0.stab _ _ (β0 j).2⟩ a

theorem rep_tT (g : PadicGeneralLinearProduct D) (τ' : Fac D → Fin d) :
    WeylModulePadicRepresentation (WFb W0) g (tT β0 τ') = ∑ τ : Fac D → Fin d, (∏ i, FactorMatrixCoordinate β0 g i (τ i) (τ' i)) • tT β0 τ := by
  have e1 : WeylModulePadicRepresentation (WFb W0) g (tT β0 τ') =
      tp W0 (fun i : Fac D => W0.ξ (embeddingFactorHom D i g) ((β0 (τ' i) : W0.S) : TensorPowerDetModel (Ql J.p) D.N W0.m)) :=
    PiTensorProduct.map_tprod _ _
  have e2 : ∀ i, W0.ξ (embeddingFactorHom D i g) ((β0 (τ' i) : W0.S) : TensorPowerDetModel (Ql J.p) D.N W0.m) =
      ∑ a, FactorMatrixCoordinate β0 g i a (τ' i) • ((β0 a : W0.S) : TensorPowerDetModel (Ql J.p) D.N W0.m) := by
    intro i
    have := congrArg Subtype.val (β0.sum_repr ⟨_, W0.stab (embeddingFactorHom D i g) _ (β0 (τ' i)).2⟩)
    rw [Submodule.coe_sum] at this
    exact this.symm
  rw [e1]
  rw [show (fun i : Fac D => W0.ξ (embeddingFactorHom D i g) ((β0 (τ' i) : W0.S) : TensorPowerDetModel (Ql J.p) D.N W0.m)) =
    fun i => ∑ a, FactorMatrixCoordinate β0 g i a (τ' i) • ((β0 a : W0.S) : TensorPowerDetModel (Ql J.p) D.N W0.m) from funext e2]
  exact tprod_expand β0 _

end tens
end ArtinGaloisProofs.CoefficientLatticeEmbeddingPlaces
