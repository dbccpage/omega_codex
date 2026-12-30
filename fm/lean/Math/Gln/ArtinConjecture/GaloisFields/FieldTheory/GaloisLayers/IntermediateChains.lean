import Gln.ArtinConjecture.GaloisFields.FieldTheory.GaloisLayers.NilpotentSubnormalChain
import Gln.ArtinConjecture.GaloisFields.FieldTheory.GaloisLayers.PrimeDegreeStep
set_option autoImplicit false
open DworkFamily.St
noncomputable section
namespace ArtinGaloisProofs.layerMult

theorem gal_normal {F L M : Fld} (h : F ≤ L) (hg : letI := ArtinGalois.alg h; IsGalois F L) (hFM : F ≤ M)
    (hML : M ≤ L) : ((DworkFamily.St.Gal L).subgroupOf (DworkFamily.St.Gal M)).Normal := by
  have hN : Normal F (IntermediateField.extendScalars h) := by
    letI := ArtinGalois.alg h
    have : Normal F L := hg.to_normal
    exact this
  have hLM : DworkFamily.St.Gal L ≤ DworkFamily.St.Gal M := IntermediateField.fixingSubgroup_antitone hML
  rw [Subgroup.normal_subgroupOf_iff hLM]
  intro t s ht hs
  have hsF : s⁻¹ ∈ DworkFamily.St.Gal F :=
    IntermediateField.fixingSubgroup_antitone hFM (inv_mem hs)
  let σ : Qb ≃ₐ[F] Qb := AlgEquiv.ofRingEquiv (f := (s⁻¹ : AbsGaloisRat).toRingEquiv) (fun a =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hsF a a.2)
  have hmap := (IntermediateField.normal_iff_forall_map_le'.1 hN) σ
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  have hx' : s⁻¹ x ∈ L := hmap ⟨x, hx, rfl⟩
  have e1 : t (s⁻¹ x) = s⁻¹ x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 ht _ hx'
  show (s * t * s⁻¹) x = x
  simp only [AlgEquiv.mul_apply, e1]
  exact (AlgEquiv.apply_symm_apply _ _)

theorem gal_fixedField {L : Fld} [FiniteDimensional ℚ L] (K : Subgroup AbsGaloisRat) (hLK : DworkFamily.St.Gal L ≤ K) :
    DworkFamily.St.Gal (IntermediateField.fixedField K) = K := by
  have hLo : IsOpen ((DworkFamily.St.Gal L : Subgroup AbsGaloisRat) : Set AbsGaloisRat) := IntermediateField.fixingSubgroup_isOpen L
  have hKo : IsOpen (K : Set AbsGaloisRat) := Subgroup.isOpen_mono hLK hLo
  have hKc : IsClosed (K : Set AbsGaloisRat) := Subgroup.isClosed_of_isOpen K hKo
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨K, hKc⟩

theorem finite_quot {L M : Fld} [NumberField L] [NumberField M] (hML : M ≤ L) :
    Finite (DworkFamily.St.Gal M ⧸ (DworkFamily.St.Gal L).subgroupOf (DworkFamily.St.Gal M)) := by
  have h1 : (DworkFamily.St.Gal L).relIndex (DworkFamily.St.Gal M) ≠ 0 := by
    rw [gal_eq, gal_eq, ← TotallyRealFunctoriality.QuadraticStepLifting.rf hML, IntermediateField.relfinrank_eq_finrank_of_le hML]
    have hQ : FiniteDimensional ℚ (IntermediateField.extendScalars hML) := (inferInstance : FiniteDimensional ℚ L)
    have : FiniteDimensional M (IntermediateField.extendScalars hML) :=
      Module.Finite.of_restrictScalars_finite ℚ M _
    exact Module.finrank_pos.ne'
  have : ((DworkFamily.St.Gal L).subgroupOf (DworkFamily.St.Gal M)).FiniteIndex := ⟨h1⟩
  exact Subgroup.finite_quotient_of_finiteIndex

def IsPrimeIndexLayerStep (F L : Fld) (E' E : Fld) : Prop :=
  ∃ _ : E ≤ E', F ≤ E ∧ E' ≤ L ∧ ((DworkFamily.St.Gal E').subgroupOf (DworkFamily.St.Gal E)).Normal ∧
    ((DworkFamily.St.Gal E').relIndex (DworkFamily.St.Gal E)).Prime

theorem pstep_chain_le {G : Type} [Group G] {A B : Subgroup G} (h : Relation.ReflTransGen IsNormalOfPrimeIndex A B) : A ≤ B := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans h.1

theorem field_chain {F L M : Fld} [NumberField L] [NumberField M] (h : F ≤ L)
    (hg : letI := ArtinGalois.alg h; IsGalois F L) (hM : ArtinGalois.FieldTowers.ALayer F L M) (K : Subgroup AbsGaloisRat)
    (hLK : DworkFamily.St.Gal L ≤ K) (hKM : K ≤ DworkFamily.St.Gal M) :
    Relation.ReflTransGen (IsPrimeIndexLayerStep F L) (IntermediateField.fixedField K) M := by
  obtain ⟨hFM, hML, m, hm⟩ := hM
  have hLM : DworkFamily.St.Gal L ≤ DworkFamily.St.Gal M := IntermediateField.fixingSubgroup_antitone hML
  have := finite_quot hML
  have hc := chain_rel (DworkFamily.St.Gal M) (DworkFamily.St.Gal L) hLM (gal_normal h hg hFM hML) m hm K hLK hKM
  have hfix : ∀ X : Subgroup AbsGaloisRat, DworkFamily.St.Gal L ≤ X → IntermediateField.fixedField X ≤ L := fun X hX => by
    calc IntermediateField.fixedField X ≤ IntermediateField.fixedField (DworkFamily.St.Gal L) :=
          IntermediateField.fixedField_antitone hX
      _ = L := InfiniteGalois.fixedField_fixingSubgroup L
  have hMfix : ∀ X : Subgroup AbsGaloisRat, X ≤ DworkFamily.St.Gal M → M ≤ IntermediateField.fixedField X := fun X hX => by
    calc M = IntermediateField.fixedField (DworkFamily.St.Gal M) := (InfiniteGalois.fixedField_fixingSubgroup M).symm
      _ ≤ IntermediateField.fixedField X := IntermediateField.fixedField_antitone hX
  revert hLK
  refine Relation.ReflTransGen.head_induction_on hc ?_ ?_
  · intro _
    rw [show IntermediateField.fixedField (DworkFamily.St.Gal M) = M from InfiniteGalois.fixedField_fixingSubgroup M]
  · intro X Y hXY hYS ih hLX
    have hLY : DworkFamily.St.Gal L ≤ Y := hLX.trans hXY.1
    have hYM : Y ≤ DworkFamily.St.Gal M := pstep_chain_le hYS
    refine Relation.ReflTransGen.head ⟨IntermediateField.fixedField_antitone hXY.1,
      hFM.trans (hMfix Y hYM), hfix X hLX, ?_, ?_⟩ (ih hLY)
    · rw [gal_fixedField (L := L) X hLX, gal_fixedField (L := L) Y hLY]; exact hXY.2.1
    · rw [gal_fixedField (L := L) X hLX, gal_fixedField (L := L) Y hLY]; exact hXY.2.2

theorem numberField_of_le {E L : Fld} [NumberField L] (h : E ≤ L) : NumberField E := by
  have hL : FiniteDimensional ℚ (Subalgebra.toSubmodule L.toSubalgebra) := (inferInstance : FiniteDimensional ℚ L)
  have hsub : Subalgebra.toSubmodule E.toSubalgebra ≤ Subalgebra.toSubmodule L.toSubalgebra := h
  have : FiniteDimensional ℚ E := Submodule.finiteDimensional_of_le hsub
  exact ⟨⟩

theorem layer_between {F L M E : Fld} (hM : ArtinGalois.FieldTowers.ALayer F L M) (hME : M ≤ E) (hEL : E ≤ L) :
    ArtinGalois.FieldTowers.ALayer F L E := by
  obtain ⟨hFM, -, m, hm⟩ := hM
  exact ⟨hFM.trans hME, hEL, m, (Subgroup.lowerCentralSeries_mono m
    (IntermediateField.fixingSubgroup_antitone hME)).trans hm⟩

theorem isGalois_of_isPrimeIndexLayerStep {F L E' E : Fld} [NumberField E] [NumberField E'] (hs : IsPrimeIndexLayerStep F L E' E) :
    ∃ hE : E ≤ E', (letI := ArtinGalois.alg hE; IsGalois E E') ∧ (letI := ArtinGalois.alg hE; (Module.finrank E E').Prime) := by
  obtain ⟨hE, -, -, hn, hp⟩ := hs
  exact ⟨hE, field_step hE hn hp⟩

end ArtinGaloisProofs.layerMult
