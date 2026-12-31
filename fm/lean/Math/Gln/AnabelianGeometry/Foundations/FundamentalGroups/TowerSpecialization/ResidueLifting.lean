import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerSpecialization.ResidueDescent
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
open PadicSections.B PadicSections.V

theorem residue_tower_surjective (hD : UnramifiedLTowerHasGoodReduction) (hU : UnramifiedLTowerLifts) (hUnr : TrivialInertiaIffUnramified)
    {l : ℕ} {k F A Fb Ab : Type} [Field k] [Field F] [Field A] [Field Fb] [Field Ab] [Algebra k F]
    [Algebra F A] {O : ValuationSubring k} [Algebra (IsLocalRing.ResidueField O) Fb] [Algebra Fb Ab]
    {S : Set (HPlace k F)} (R : GoodReductionWithPlaces k O F Fb S) (hS : IsClosedEquicharRankOneValuedField k O) (hb : twBase k F A l)
    (hb' : twBase (IsLocalRing.ResidueField O) Fb Ab l)
    (V : ValuationSubring (twT k F A l S)) (hVc : V.comap (algebraMap F (twT k F A l S)) = R.Gr.A)
    (ψ0 : Fb →+* IsLocalRing.ResidueField V)
    (hψ0 : ∀ c : R.Gr.A, ψ0 (R.Gr.res c) =
      IsLocalRing.residue V ⟨algebraMap F (twT k F A l S) c, map_coe_mem_of_comap_eq hVc c⟩)
    (φκ : IsLocalRing.ResidueField V →+* Ab) (hφ : ∀ c : Fb, φκ (ψ0 c) = algebraMap Fb Ab c) :
    ∀ y : Ab, y ∈ twT (IsLocalRing.ResidueField O) Fb Ab l R.redSet → ∃ b : V, φκ (IsLocalRing.residue V b) = y := by
  intro y hy
  have hlR : (l : IsLocalRing.ResidueField O) ≠ 0 := hb'.2.2.2.2.2
  obtain ⟨E', ⟨hE'fin, hE'gal, hE'deg, hE'unr⟩, hyE'⟩ := towerLayersDirected_mem hb' R.redSet hy
  let _ : Algebra (IsLocalRing.ResidueField O) Ab :=
    ((algebraMap Fb Ab).comp (algebraMap (IsLocalRing.ResidueField O) Fb)).toAlgebra
  have : IsScalarTower (IsLocalRing.ResidueField O) Fb Ab :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hu0 : IsUnramifiedOffPlaces R.redSet E' :=
    (hUnr (IsLocalRing.ResidueField O) Fb Ab l hb'.1 hb'.2.1 hb'.2.2.2.2.1 hlR R.redSet E'
      hE'fin hE'gal hE'deg).1 hE'unr
  have hu : IsUnramifiedOffPlaces R.redSet E' := hu0
  obtain ⟨F', _, _, _, _, hFfin, hFgal, hFrank, hFunr, R', hcomap, -, -, hcompat⟩ :=
    hU k O F Fb S l hS hb.2.2.2.2.1 hlR R E' hE'deg hu
  have hTwoTorsionFieldDegreeLe : ∃ a : ℕ, Module.finrank F F' = l ^ a := by
    obtain ⟨a, ha⟩ := hE'deg
    exact ⟨a, hFrank.trans ha⟩
  have : IsAlgClosed A := hb.2.2.1
  have : Algebra.IsAlgebraic F F' := Algebra.IsAlgebraic.of_finite F F'
  let j0 : F' →ₐ[F] A := IsAlgClosed.lift
  let e : F' ≃ₐ[F] j0.fieldRange := AlgEquiv.ofInjectiveField j0
  have hEfin : FiniteDimensional F j0.fieldRange := LinearEquiv.finiteDimensional e.toLinearEquiv
  have hEgal : IsGalois F j0.fieldRange := IsGalois.of_algEquiv e
  have hEdeg : ∃ a : ℕ, Module.finrank F j0.fieldRange = l ^ a := by
    obtain ⟨a, ha⟩ := hTwoTorsionFieldDegreeLe
    exact ⟨a, (e.toLinearEquiv.finrank_eq).symm.trans ha⟩
  let _ : Algebra k A := ((algebraMap F A).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hEu : IsUnramifiedOffPlaces S j0.fieldRange := by
    refine isUnramifiedOffPlaces_of_equiv _ e.toRingEquiv (fun a => e.commutes a) (fun c => ?_) hFunr
    apply Subtype.ext
    show j0 (algebraMap k F' c) = algebraMap k A c
    rw [IsScalarTower.algebraMap_apply k F F', j0.commutes]
    rfl
  have hEw : twUnramOff k F A S j0.fieldRange :=
    (hUnr k F A l hb.1 hb.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2 _ _ hEfin hEgal hEdeg).2 hEu
  have hEM : j0.fieldRange ≤ twT k F A l S := by
    unfold twT
    exact le_iSup_of_le ⟨j0.fieldRange, hEfin, hEgal, hEdeg, hEw⟩ le_rfl
  let j : F' →+* twT k F A l S :=
    (IntermediateField.inclusion hEM).toRingHom.comp e.toRingEquiv.toRingHom
  have hjF : j.comp (algebraMap F F') = algebraMap F (twT k F A l S) := by
    ext a
    show j0 (algebraMap F F' a) = algebraMap F A a
    exact j0.commutes a
  obtain ⟨Fb'', _, _, _, _, R'', -, -, -, huniq, -⟩ :=
    hD k O F Fb S l hS hb.2.2.2.2.1 hlR R F' hTwoTorsionFieldDegreeLe hFunr
  have hCD : V.comap j = R'.Gr.A := by
    have h1 := huniq (V.comap j) (by rw [ValuationSubring.comap_comap, hjF, hVc])
    have h2 := huniq R'.Gr.A hcomap
    rw [h1, h2]
  obtain ⟨ψ, hψ⟩ := exists_hom_residueField_comp_res R'.Gr.A V j hCD R'.Gr.res R'.Gr.res_surj R'.Gr.res_eq_zero
  have hψL : ∀ c : Fb, ψ (algebraMap Fb E' c) = ψ0 c := by
    intro c
    obtain ⟨⟨a, ha⟩, rfl⟩ := R.Gr.res_surj c
    have hmem' : algebraMap F F' a ∈ R'.Gr.A := by
      have : a ∈ R'.Gr.A.comap (algebraMap F F') := hcomap ▸ ha
      exact this
    have h1 := hcompat a ha
    rw [goodReduction_red_eq_res _ _ ha, goodReduction_red_eq_res _ _ hmem'] at h1
    rw [← h1, hψ, hψ0]
    apply congrArg
    apply Subtype.ext
    apply Subtype.ext
    show j0 (algebraMap F F' a) = algebraMap F A a
    exact j0.commutes _
  let φ' : E' →ₐ[Fb] Ab :=
    { toRingHom := φκ.comp ψ
      commutes' := fun c => by
        show φκ (ψ (algebraMap Fb E' c)) = algebraMap Fb Ab c
        rw [hψL, hφ] }
  have hrange : φ'.fieldRange = E' := AlgHom.fieldRange_of_normal φ'
  have hy' : y ∈ φ'.fieldRange := by rw [hrange]; exact hyE'
  obtain ⟨y', hy'⟩ := hy'
  obtain ⟨c, rfl⟩ := R'.Gr.res_surj y'
  refine ⟨⟨j c, map_coe_mem_of_comap_eq hCD c⟩, ?_⟩
  rw [← hy']
  show φκ _ = φκ (ψ (R'.Gr.res c))
  rw [hψ]

end PadicSections.G.FunctionFieldLanglands
