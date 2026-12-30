import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerSpecialization.Statements
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.TowerStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.DirectedLayers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionResidue.ResidueMapFactorisation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionResidue.UnramifiedTransport
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
open PadicSections.B PadicSections.V

theorem goodReduction_red_eq_res {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (a : F) (h : a ∈ G.A) : G.red a = G.res ⟨a, h⟩ := by
  unfold GoodRed.red
  exact dif_pos h

theorem fieldRange_le_tower_of_unramified (hUnr : TrivialInertiaIffUnramified) {l : ℕ} {K L A : Type} [Field K] [Field L]
    [Algebra K L] [Field A] [Algebra L A] {S : Set (HPlace K L)} (hb : twBase K L A l)
    (Fb' : Type) [Field Fb'] [Algebra L Fb'] [Algebra K Fb'] [IsScalarTower K L Fb']
    [FiniteDimensional L Fb'] [IsGalois L Fb'] (hdeg : ∃ a : ℕ, Module.finrank L Fb' = l ^ a)
    (hu : IsUnramifiedOffPlaces S Fb') (φ : Fb' →ₐ[L] A) : φ.fieldRange ≤ twT K L A l S := by
  let e : Fb' ≃ₐ[L] φ.fieldRange := AlgEquiv.ofInjectiveField φ
  have hfin : FiniteDimensional L φ.fieldRange := LinearEquiv.finiteDimensional e.toLinearEquiv
  have hgal : IsGalois L φ.fieldRange := IsGalois.of_algEquiv e
  have hdeg' : ∃ a : ℕ, Module.finrank L φ.fieldRange = l ^ a := by
    obtain ⟨a, ha⟩ := hdeg
    exact ⟨a, (e.toLinearEquiv.finrank_eq).symm.trans ha⟩
  let _ : Algebra K A := ((algebraMap L A).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hu' : IsUnramifiedOffPlaces S φ.fieldRange := by
    refine isUnramifiedOffPlaces_of_equiv S e.toRingEquiv (fun a => e.commutes a) (fun c => ?_) hu
    apply Subtype.ext
    show φ (algebraMap K Fb' c) = algebraMap K A c
    rw [IsScalarTower.algebraMap_apply K L Fb', φ.commutes]
    rfl
  have hw : twUnramOff K L A S φ.fieldRange :=
    (hUnr K L A l hb.1 hb.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2 S φ.fieldRange hfin hgal hdeg').2 hu'
  unfold twT
  exact le_iSup_of_le ⟨φ.fieldRange, hfin, hgal, hdeg', hw⟩ le_rfl

theorem residue_mem_reduction_of_finite_layer (hD : UnramifiedLTowerHasGoodReduction) (hUnr : TrivialInertiaIffUnramified)
    {l : ℕ} {k F A Fb : Type} [Field k] [Field F] [Field A] [Field Fb] [Algebra k F] [Algebra F A]
    {O : ValuationSubring k} [Algebra (IsLocalRing.ResidueField O) Fb]
    {S : Set (HPlace k F)} (R : GoodReductionWithPlaces k O F Fb S) (hS : IsClosedEquicharRankOneValuedField k O) (hb : twBase k F A l)
    (hlR : (l : IsLocalRing.ResidueField O) ≠ 0)
    (V : ValuationSubring (twT k F A l S)) (hVc : V.comap (algebraMap F (twT k F A l S)) = R.Gr.A)
    (ψ0 : Fb →+* IsLocalRing.ResidueField V)
    (hψ0 : ∀ c : R.Gr.A, ψ0 (R.Gr.res c) =
      IsLocalRing.residue V ⟨algebraMap F (twT k F A l S) c, map_coe_mem_of_comap_eq hVc c⟩)
    (b : V) :
    ∃ (Fb' : Type) (_ : Field Fb') (_ : Algebra Fb Fb') (_ : Algebra (IsLocalRing.ResidueField O) Fb')
      (_ : IsScalarTower (IsLocalRing.ResidueField O) Fb Fb'),
      FiniteDimensional Fb Fb' ∧ IsGalois Fb Fb' ∧ (∃ a : ℕ, Module.finrank Fb Fb' = l ^ a) ∧
      IsUnramifiedOffPlaces R.redSet Fb' ∧
      ∃ ψ : Fb' →+* IsLocalRing.ResidueField V, (∀ c : Fb, ψ (algebraMap Fb Fb' c) = ψ0 c) ∧
        IsLocalRing.residue V b ∈ ψ.range := by
  obtain ⟨E, hE, hbE⟩ := towerLayersDirected_mem hb S (b : twT k F A l S).2
  have hEM := towerLayersDirected_le hE
  obtain ⟨hfin, hgal, hdeg, hunr⟩ := hE
  let _ : Algebra k A := ((algebraMap F A).comp (algebraMap k F)).toAlgebra
  have _ : IsScalarTower k F A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcu : IsUnramifiedOffPlaces S E :=
    (hUnr k F A l hb.1 hb.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2 S E hfin hgal hdeg).1 hunr
  obtain ⟨Fb', _, _, _, _, R', hcomap, -, -, huniq, hcompat, hfin', hgal', hdeg', hunr', -, -⟩ :=
    hD k O F Fb S l hS hb.2.2.2.2.1 hlR R E hdeg hcu
  let j : E →+* twT k F A l S := (IntermediateField.inclusion hEM).toRingHom
  have hjF : j.comp (algebraMap F E) = algebraMap F (twT k F A l S) := by ext a; rfl
  have hCD : V.comap j = R'.Gr.A := huniq _ (by rw [ValuationSubring.comap_comap, hjF, hVc])
  obtain ⟨ψ, hψ⟩ := exists_hom_residueField_comp_res R'.Gr.A V j hCD R'.Gr.res R'.Gr.res_surj R'.Gr.res_eq_zero
  refine ⟨Fb', inferInstance, inferInstance, inferInstance, inferInstance, hfin', hgal',
    ⟨hdeg.choose, hdeg'.trans hdeg.choose_spec⟩, ?_, ψ, fun c => ?_, ?_⟩
  · exact hunr'
  · obtain ⟨⟨a, ha⟩, rfl⟩ := R.Gr.res_surj c
    have hmem' : algebraMap F E a ∈ R'.Gr.A := by
      have : a ∈ R'.Gr.A.comap (algebraMap F E) := hcomap ▸ ha
      exact this
    have h1 := hcompat a ha
    rw [goodReduction_red_eq_res _ _ ha, goodReduction_red_eq_res _ _ hmem'] at h1
    rw [← h1, hψ, hψ0]
    rfl
  · have hc : (⟨((b : twT k F A l S) : A), hbE⟩ : E) ∈ R'.Gr.A := by
      rw [← hCD]
      show j ⟨_, hbE⟩ ∈ V
      exact b.2
    refine ⟨R'.Gr.res ⟨_, hc⟩, ?_⟩
    rw [hψ]
    rfl

end PadicSections.G.FunctionFieldLanglands
