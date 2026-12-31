import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TowerReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.TowerReduction.UniqueValuationRing
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionResidue.ResidueMapFactorisation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionResidue.UnramifiedTransport
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.TowerStatements
import Gln.AnabelianGeometry.Foundations.Assembly.GoodReduction.KummerTowerDown
import Gln.AnabelianGeometry.Foundations.Assembly.GoodReduction.TowerUp
import Gln.AnabelianGeometry.Foundations.Assembly.GoodReduction.Lift
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.InertiaAndParameters
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.DirectedLayers

noncomputable section
namespace PadicSections
namespace G
namespace TowerResidueSurjective

open PadicSections.B PadicSections.V

theorem up {l n g : ℕ} {E F A : Type} [Field E] [Field F] [Algebra E F] [Field A] [Algebra F A]
    {O : ValuationSubring E} {S : Fin n → HPlace E F} {Fb : Type} [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] {R : GoodReductionWithPlaces E O F Fb (Set.range S)}
    (hH : TowerReductionParts.Hyp l n g E F A O S Fb R)
    (W : ValuationSubring (twT E F A l (Set.range S)))
    (hW : W.comap (algebraMap F (twT E F A l (Set.range S))) = R.Gr.A)
    (ι : Fb →+* IsLocalRing.ResidueField W)
    (hι : ∀ c : R.Gr.A, ι (R.Gr.res c) =
      IsLocalRing.residue W ⟨algebraMap F _ (c : F), map_coe_mem_of_comap_eq hW c⟩)
    (Sb : Fin n → HPlace (IsLocalRing.ResidueField O) Fb) (hred : R.redSet = Set.range Sb)
    (Λ : IsLocalRing.ResidueField W →+* AlgebraicClosure Fb)
    (hΛ : ∀ a : Fb, Λ (ι a) = algebraMap Fb (AlgebraicClosure Fb) a) :
    ∀ y : AlgebraicClosure Fb,
      y ∈ twT (IsLocalRing.ResidueField O) Fb (AlgebraicClosure Fb) l (Set.range Sb) →
      ∃ b : W, Λ (IsLocalRing.residue W b) = y := by
  classical
  intro y hy
  obtain ⟨hl, hE, hl0, hC, -⟩ := hH
  have hlE : (l : E) ≠ 0 := TowerValuationRingUnique.natCast_ne_zero_of_residueField₂ l hl0
  have hAc : IsAlgClosed A := hC.2.2.2.2.1
  have hbase : twBase (IsLocalRing.ResidueField O) Fb (AlgebraicClosure Fb) l :=
    ⟨hE.2.2.1, R.Gr.isFunField_reduction, inferInstance, inferInstance, hl, hl0⟩
  obtain ⟨E', hE'fin, hE'gal, hE'deg, hE'unr, hyE⟩ :=
    towerLayersDirected_main _ Fb (AlgebraicClosure Fb) l hbase (Set.range Sb) {y} (fun x hx => by
      rw [Finset.mem_singleton] at hx; rw [hx]; exact hy)
  have hyE' : y ∈ E' := hyE _ (Finset.mem_singleton_self _)
  have := hE'fin
  have := hE'gal
  have hu0 : IsUnramifiedOffPlaces (Set.range Sb) E' :=
    (trivial_inertia_iff_unramified _ Fb (AlgebraicClosure Fb) l hE.2.2.1 R.Gr.isFunField_reduction hl hl0 (Set.range Sb) E'
      hE'fin hE'gal hE'deg).1 hE'unr
  have hu : IsUnramifiedOffPlaces R.redSet E' := by rw [hred]; exact hu0
  obtain ⟨F', _, _, _, _, hFfin, hFgal, hFrank, hFunr, R', hcomap, -, -, hcompat⟩ :=
    unramifiedTowerLifts_of_functionLifting divisibleDivisorFunctionLifting_holds E O F Fb (Set.range S) l hE hl hl0 R E' hE'deg hu
  have := hFfin
  have := hFgal
  have hTwoTorsionFieldDegreeLe : ∃ a : ℕ, Module.finrank F F' = l ^ a := by
    obtain ⟨a, ha⟩ := hE'deg
    exact ⟨a, hFrank.trans ha⟩
  let j0 : F' →ₐ[F] A := IsAlgClosed.lift
  let e : F' ≃ₐ[F] j0.fieldRange := AlgEquiv.ofInjectiveField j0
  have hEfin : FiniteDimensional F j0.fieldRange := LinearEquiv.finiteDimensional e.toLinearEquiv
  have hEgal : IsGalois F j0.fieldRange := IsGalois.of_algEquiv e
  have hEdeg : ∃ a : ℕ, Module.finrank F j0.fieldRange = l ^ a := by
    obtain ⟨a, ha⟩ := hTwoTorsionFieldDegreeLe
    exact ⟨a, (e.toLinearEquiv.finrank_eq).symm.trans ha⟩
  let _ : Algebra E A := ((algebraMap F A).comp (algebraMap E F)).toAlgebra
  have : IsScalarTower E F A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hEu : IsUnramifiedOffPlaces (Set.range S) j0.fieldRange := by
    refine isUnramifiedOffPlaces_of_equiv _ e.toRingEquiv (fun a => e.commutes a) (fun c => ?_) hFunr
    apply Subtype.ext
    show j0 (algebraMap E F' c) = algebraMap E A c
    rw [IsScalarTower.algebraMap_apply E F F', j0.commutes]
    rfl
  have hEw : twUnramOff E F A (Set.range S) j0.fieldRange :=
    (trivial_inertia_iff_unramified E F A l hE.1 R.Gr.fun_F hl hlE _ _ hEfin hEgal hEdeg).2 hEu
  have hEM : j0.fieldRange ≤ twT E F A l (Set.range S) := by
    unfold twT
    exact le_iSup_of_le (ι := {M : IntermediateField F A // FiniteDimensional F M ∧ IsGalois F M ∧
      (∃ a : ℕ, Module.finrank F M = l ^ a) ∧ twUnramOff E F A (Set.range S) M})
      (f := fun M => M.1) ⟨j0.fieldRange, hEfin, hEgal, hEdeg, hEw⟩ le_rfl
  let j : F' →+* twT E F A l (Set.range S) :=
    (IntermediateField.inclusion hEM).toRingHom.comp e.toRingEquiv.toRingHom
  have hjF : j.comp (algebraMap F F') = algebraMap F (twT E F A l (Set.range S)) := by
    ext a
    show j0 (algebraMap F F' a) = algebraMap F A a
    exact j0.commutes a
  obtain ⟨Fb'', _, _, _, _, R'', -, -, -, huniq, -⟩ :=
    unramifiedTowerHasGoodReduction_holds E O F Fb (Set.range S) l hE hl hl0 R F' hTwoTorsionFieldDegreeLe hFunr
  have hCD : W.comap j = R'.Gr.A := by
    have h1 := huniq (W.comap j) (by rw [ValuationSubring.comap_comap, hjF, hW])
    have h2 := huniq R'.Gr.A hcomap
    rw [h1, h2]
  obtain ⟨ψ, hψ⟩ := exists_hom_residueField_comp_res R'.Gr.A W j hCD R'.Gr.res R'.Gr.res_surj R'.Gr.res_eq_zero
  have hψFb : ∀ a : Fb, ψ (algebraMap Fb E' a) = ι a := by
    intro a
    obtain ⟨c, rfl⟩ := R.Gr.res_surj a
    have hmem' : algebraMap F F' (c : F) ∈ R'.Gr.A := by
      have : (c : F) ∈ R'.Gr.A.comap (algebraMap F F') := by rw [hcomap]; exact c.2
      exact this
    have h1 := hcompat _ c.2
    rw [Defs_red_mem _ c.2, Defs_red_mem _ hmem'] at h1
    rw [← h1, hψ, hι]
    apply congrArg
    apply Subtype.ext
    apply Subtype.ext
    show j0 (algebraMap F F' (c : F)) = algebraMap F A (c : F)
    exact j0.commutes _
  let φ' : E' →ₐ[Fb] AlgebraicClosure Fb :=
    { toRingHom := Λ.comp ψ
      commutes' := fun a => by
        show Λ (ψ (algebraMap Fb E' a)) = algebraMap Fb (AlgebraicClosure Fb) a
        rw [hψFb, hΛ] }
  have hrange : φ'.fieldRange = E' := AlgHom.fieldRange_of_normal φ'
  have hy' : y ∈ φ'.fieldRange := by rw [hrange]; exact hyE'
  obtain ⟨y', hy'⟩ := hy'
  obtain ⟨c, rfl⟩ := R'.Gr.res_surj y'
  refine ⟨⟨j c, map_coe_mem_of_comap_eq hCD c⟩, ?_⟩
  rw [← hy']
  show Λ _ = Λ (ψ (R'.Gr.res c))
  rw [hψ]

end TowerResidueSurjective
end G
end PadicSections
