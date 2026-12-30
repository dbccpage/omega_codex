import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.ClosedForms
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FiniteFactors
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.IntegralTensorModel
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LatticeIntegralStability
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois ArtinGalois.Fam

variable {B : Base} {D : Datum B}

lemma factorComponent_isIntegralUnitOver {g : PadicGeneralLinearProduct D} (hg : IsIntegralAboveP g) (i : Fac D) : IsIntegralUnitOver (Zbp B) (embeddingFactorHom D i g) := by
  have h : IsIntegralUnitOver (Zbp B) (Matrix.GeneralLinearGroup.map i.2.1 (g i.1)) := by
    refine ⟨fun a b => mem_Zbp.mpr (norm_emb i.2.1 i.2.2 ((hg i.1).1 a b)), fun a b => ?_⟩
    rw [← map_inv]
    exact mem_Zbp.mpr (norm_emb i.2.1 i.2.2 ((hg i.1).2 a b))
  unfold embeddingFactorHom
  split
  · exact h
  · exact h.th

lemma factorComponent_of_up {i : Fac D} (h : i.Up) (g : PadicGeneralLinearProduct D) : embeddingFactorHom D i g = Matrix.GeneralLinearGroup.map i.2.1 (g i.1) := by
  unfold embeddingFactorHom
  rw [if_pos h]
  rfl

lemma factorComponent_of_not_up {i : Fac D} (h : ¬ i.Up) (g : PadicGeneralLinearProduct D) :
    embeddingFactorHom D i g = inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map i.2.1 (g i.1)) := by
  unfold embeddingFactorHom
  rw [if_neg h]
  rfl

lemma factorComponent_eq_map_galois {c : Coef B} (s : Ql B.p ≃ₐ[c.Ep] Ql B.p) (w : PlP D)
    (σ σ' : {σ : w.1.adicCompletion D.K →+* Ql B.p // Continuous σ})
    (h : (s : Ql B.p →+* Ql B.p).comp σ'.1 = σ.1) (g : PadicGeneralLinearProduct D) :
    embeddingFactorHom D ⟨w, σ⟩ g = Matrix.GeneralLinearGroup.map s.toRingEquiv.toRingHom (embeddingFactorHom D ⟨w, σ'⟩ g) := by
  have hup : Fac.Up (⟨w, σ⟩ : Fac D) ↔ Fac.Up (⟨w, σ'⟩ : Fac D) := up_gal s _ _ (by
    show σ.1.comp _ = _
    rw [← h]; rfl)
  have hm : Matrix.GeneralLinearGroup.map σ.1 (g w) =
      Matrix.GeneralLinearGroup.map s.toRingEquiv.toRingHom (Matrix.GeneralLinearGroup.map σ'.1 (g w)) := by
    rw [← h]; rfl
  by_cases hu : Fac.Up (⟨w, σ⟩ : Fac D)
  · exact (factorComponent_of_up hu g).trans (hm.trans (congrArg _ (factorComponent_of_up (hup.mp hu) g).symm))
  · exact ((factorComponent_of_not_up hu g).trans (congrArg (⇑inverseTransposeHom₄) hm)).trans
      ((thetaGL_map_ringHom _ _).trans (congrArg _ (factorComponent_of_not_up (mt hup.mpr hu) g).symm))

variable {W0 : BasicWeightData D}

lemma coefficientRep_tprod_eq_tprod_factorComponent (g : PadicGeneralLinearProduct D) (x : ∀ i : Fac D, TensorPowerDetModel (Ql B.p) D.N W0.m) :
    WeylModulePadicRepresentation (WFb W0) g (PiTensorProduct.tprod (Ql B.p) x) =
      PiTensorProduct.tprod (Ql B.p) fun i => W0.ξ (embeddingFactorHom D i g) (x i) := by
  show PiTensorProduct.map _ (PiTensorProduct.tprod (Ql B.p) x) = _
  exact PiTensorProduct.map_tprod (s := fun i : Fac D => TensorPowerDetModel (Ql B.p) D.N (WFb W0 i.tau).m) _ x

lemma VRep_mem_Vlam_of_isIntegralAboveP {g : PadicGeneralLinearProduct D} (hg : IsIntegralAboveP g) {x : AmbientWeightTensorSpace (WFb W0)} (hx : x ∈ WeylModuleLattice (Zbp B) (WFb W0)) :
    WeylModulePadicRepresentation (WFb W0) g x ∈ WeylModuleLattice (Zbp B) (WFb W0) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    exact Submodule.subset_span
      ⟨fun i => W0.ξ (embeddingFactorHom D i g) (f i), fun i => lat_act W0 (factorComponent_isIntegralUnitOver hg i) (hf i), coefficientRep_tprod_eq_tprod_factorComponent g f⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ a hx

lemma gal_comm {c : Coef B} (s : Ql B.p ≃ₐ[c.Ep] Ql B.p) (f : AmbientWeightTensorSpace (WFb W0) →+ AmbientWeightTensorSpace (WFb W0))
    (hf : IsGalV c W0 s f) (g : PadicGeneralLinearProduct D) (x : AmbientWeightTensorSpace (WFb W0)) :
    f (WeylModulePadicRepresentation (WFb W0) g x) = WeylModulePadicRepresentation (WFb W0) g (f x) := by
  let P : Submodule (Ql B.p) (AmbientWeightTensorSpace (WFb W0)) :=
    { carrier := {x | f (WeylModulePadicRepresentation (WFb W0) g x) = WeylModulePadicRepresentation (WFb W0) g (f x)}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add] at *
        rw [ha, hb]
      zero_mem' := by simp
      smul_mem' := fun r a ha => by
        simp only [Set.mem_setOf_eq] at *
        rw [map_smul, hf.1, ha, hf.1, map_smul] }
  haveI := finite_Fac (D := D)
  have hgen : ∀ m : ∀ i : Fac D, ∀ j, TensorModelFactor (Ql B.p) D.N W0.m j,
      (PiTensorProduct.tprod (Ql B.p) fun i => PiTensorProduct.tprod (Ql B.p) (m i) : AmbientWeightTensorSpace (WFb W0)) ∈ P := by
    intro m
    let pre : ∀ (w : PlP D), {σ : w.1.adicCompletion D.K →+* Ql B.p // Continuous σ} →
        {σ : w.1.adicCompletion D.K →+* Ql B.p // Continuous σ} :=
      fun w σ => ⟨(s.symm : Ql B.p →+* Ql B.p).comp σ.1, (cont_gal s.symm).comp σ.2⟩
    let m' : ∀ i : Fac D, ∀ j, TensorModelFactor (Ql B.p) D.N W0.m j :=
      fun i => sT s.toRingEquiv.toRingHom (m ⟨i.1, pre i.1 i.2⟩)
    have uniq : ∀ (w : PlP D) (σ σ' : {σ : w.1.adicCompletion D.K →+* Ql B.p // Continuous σ}),
        (s : Ql B.p →+* Ql B.p).comp σ'.1 = σ.1 → pre w σ = σ' := by
      intro w σ σ' h
      refine Subtype.ext (RingHom.ext fun x => ?_)
      show s.symm (σ.1 x) = σ'.1 x
      rw [← h]
      exact s.symm_apply_apply _
    have hm : ∀ (w : PlP D) (σ σ' : {σ : w.1.adicCompletion D.K →+* Ql B.p // Continuous σ}),
        (s : Ql B.p →+* Ql B.p).comp σ'.1 = σ.1 →
          m' ⟨w, σ⟩ = sT s.toRingEquiv.toRingHom (m ⟨w, σ'⟩) := by
      intro w σ σ' h
      show sT _ (m ⟨w, pre w σ⟩) = _
      rw [uniq w σ σ' h]
    have hA : ∀ m : ∀ i : Fac D, ∀ j, TensorModelFactor (Ql B.p) D.N W0.m j,
        WeylModulePadicRepresentation (WFb W0) g (PiTensorProduct.tprod (Ql B.p) fun i => PiTensorProduct.tprod (Ql B.p) (m i)) =
          PiTensorProduct.tprod (Ql B.p) fun i =>
            PiTensorProduct.tprod (Ql B.p) (pureTensorFactorAction W0.k (embeddingFactorHom D i g) (m i)) := fun m =>
      (coefficientRep_tprod_eq_tprod_factorComponent g _).trans (congrArg _ (funext fun i => tensorPowerDetRep_tprod _ _))
    show f _ = WeylModulePadicRepresentation (WFb W0) g (f _)
    refine ((congrArg (⇑f) (hA m)).trans ?_).trans
      ((congrArg (⇑(WeylModulePadicRepresentation (WFb W0) g)) (hf.2 m m' hm)).trans (hA m')).symm
    refine hf.2 _ _ fun w σ σ' h => ?_
    show pureTensorFactorAction W0.k _ (m' ⟨w, σ⟩) = _
    rw [hm w σ σ' h, mapFactors_pureTensorFactorAction, factorComponent_eq_map_galois s w σ σ' h]
  have htop : ∀ x : AmbientWeightTensorSpace (WFb W0), x ∈ P := by
    intro x
    have h1 : ∀ v : ∀ i : Fac D, TensorPowerDetModel (Ql B.p) D.N W0.m, PiTensorProduct.tprod (Ql B.p) v ∈ P :=
      commutingProductMultilinear_span (PiTensorProduct.tprod (Ql B.p)) (fun _ => Set.range (PiTensorProduct.tprod (Ql B.p)))
        (fun _ => PiTensorProduct.span_tprod_eq_top) P fun v hv => by
          choose m hm using hv
          rw [show v = fun i => PiTensorProduct.tprod (Ql B.p) (m i) from funext fun i => (hm i).symm]
          exact hgen m
    have hx : x ∈ Submodule.span (Ql B.p) (Set.range (PiTensorProduct.tprod (Ql B.p))) := by
      rw [PiTensorProduct.span_tprod_eq_top]; trivial
    exact Submodule.span_le.mpr (by rintro _ ⟨v, rfl⟩; exact h1 v) hx
  exact htop x

end ArtinGaloisProofs.LatticeIntegralStability

namespace ArtinGalois.Fam
open ArtinGaloisProofs.LatticeIntegralStability

theorem descendedLatticeIntegralStable_holds {B : Base} : DescendedLatticeIntegralStable (B := B) := by
  intro D c W0 g hg x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    exact Submodule.subset_span ⟨VRep_mem_Vlam_of_isIntegralAboveP hg hx.1, fun s f hf => by rw [gal_comm s f hf g, hx.2 s f hf]⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ a hx

theorem descendedLatticeIntegralStableAllBases_holds : DescendedLatticeIntegralStableAllBases := fun _ => descendedLatticeIntegralStable_holds

end ArtinGalois.Fam
