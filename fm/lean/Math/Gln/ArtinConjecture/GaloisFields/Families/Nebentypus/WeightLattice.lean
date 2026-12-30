import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.IntegralStability
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LowestWeightNebentypus
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois ArtinGalois.Fam ArtinGaloisProofs.LatticeIntegralStability

variable {B : Base} {D : Datum B}

theorem isClosed_coefficientField (c : Coef B) : IsClosed (c.Ep : Set (Ql B.p)) := by
  haveI : FiniteDimensional ℚ_[B.p] c.Ep.toSubalgebra.toSubmodule := c.fin
  exact Submodule.closed_of_finiteDimensional c.Ep.toSubalgebra.toSubmodule

theorem completion_embedding_mem_coefficientField {c : Coef B} (hEp : ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) {w : RamanujanSelberg.Pl D.K}
    (σ : w.adicCompletion D.K →+* Ql B.p) (hσ : Continuous σ) (x : w.adicCompletion D.K) : σ x ∈ c.Ep := by
  refine (HeightOneSpectrum.denseRange_algebraMap D.K w).induction_on (p := fun y => σ y ∈ c.Ep) x
    ((isClosed_coefficientField c).preimage hσ) fun k => ?_
  exact hEp (σ.comp (algebraMap D.K (w.adicCompletion D.K))) k

theorem continuous_embedding_mem_integers {c : Coef B} (hEp : ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) {w : RamanujanSelberg.Pl D.K}
    (σ : w.adicCompletion D.K →+* Ql B.p) (hσ : Continuous σ) {x : w.adicCompletion D.K} (hx : Valued.v x ≤ 1) :
    σ x ∈ CoeffIntegerSubring c :=
  Subring.mem_inf.2 ⟨completion_embedding_mem_coefficientField hEp σ hσ x, mem_Zbp.mpr (norm_emb σ hσ hx)⟩

theorem factor_integral_of_isIntegralAboveP {c : Coef B} (hEp : ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) {g : PadicGeneralLinearProduct D} (hg : IsIntegralAboveP g) (i : Fac D) :
    IsIntegralUnitOver (CoeffIntegerSubring c) (embeddingFactorHom D i g) := by
  have h : IsIntegralUnitOver (CoeffIntegerSubring c) (Matrix.GeneralLinearGroup.map i.2.1 (g i.1)) := by
    refine ⟨fun a b => continuous_embedding_mem_integers hEp i.2.1 i.2.2 ((hg i.1).1 a b), fun a b => ?_⟩
    rw [← map_inv]
    exact continuous_embedding_mem_integers hEp i.2.1 i.2.2 ((hg i.1).2 a b)
  unfold embeddingFactorHom
  split
  · exact h
  · exact h.th

theorem weightRep_tprod {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) (g : PadicGeneralLinearProduct D) (x : ∀ i : Fac D, TensorPowerDetModel (Ql B.p) D.N (W i.tau).m) :
    WeylModulePadicRepresentation W g (PiTensorProduct.tprod (Ql B.p) x) =
      PiTensorProduct.tprod (Ql B.p) fun i => (W i.tau).ξ (embeddingFactorHom D i g) (x i) := by
  show PiTensorProduct.map _ (PiTensorProduct.tprod (Ql B.p) x) = _
  exact PiTensorProduct.map_tprod (s := fun i : Fac D => TensorPowerDetModel (Ql B.p) D.N (W i.tau).m) _ x

theorem weightRep_mem_weightLattice {c : Coef B} (hEp : ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam)
    {g : PadicGeneralLinearProduct D} (hg : IsIntegralAboveP g) {x : AmbientWeightTensorSpace W} (hx : x ∈ WeylModuleLattice (CoeffIntegerSubring c) W) : WeylModulePadicRepresentation W g x ∈ WeylModuleLattice (CoeffIntegerSubring c) W := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    exact Submodule.subset_span
      ⟨fun i => (W i.tau).ξ (embeddingFactorHom D i g) (f i), fun i => lat_act (W i.tau) (factor_integral_of_isIntegralAboveP hEp hg i) (hf i), weightRep_tprod W g f⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ a hx

end ArtinGaloisProofs.LowestWeightNebentypus
