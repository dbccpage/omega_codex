import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TowerReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.TowerReduction.UniqueValuationRing
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionResidue.ResidueMapFactorisation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.TowerStatements
import Gln.AnabelianGeometry.Foundations.Assembly.GoodReduction.KummerTowerDown
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.InertiaAndParameters
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.DirectedLayers

noncomputable section
namespace PadicSections
namespace G
namespace TowerResidueDescent

open PadicSections.B PadicSections.V

theorem dn {l n g : ℕ} {E F A : Type} [Field E] [Field F] [Algebra E F] [Field A] [Algebra F A]
    {O : ValuationSubring E} {S : Fin n → HPlace E F} {Fb : Type} [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] {R : GoodReductionWithPlaces E O F Fb (Set.range S)}
    (hH : TowerReductionParts.Hyp l n g E F A O S Fb R)
    (W : ValuationSubring (twT E F A l (Set.range S)))
    (hW : W.comap (algebraMap F (twT E F A l (Set.range S))) = R.Gr.A)
    (ι : Fb →+* IsLocalRing.ResidueField W)
    (hι : ∀ c : R.Gr.A, ι (R.Gr.res c) =
      IsLocalRing.residue W ⟨algebraMap F _ (c : F), map_coe_mem_of_comap_eq hW c⟩)
    (b : W) :
    ∃ (Fb' : Type) (_ : Field Fb') (_ : Algebra Fb Fb')
      (_ : Algebra (IsLocalRing.ResidueField O) Fb')
      (_ : IsScalarTower (IsLocalRing.ResidueField O) Fb Fb'),
      FiniteDimensional Fb Fb' ∧ IsGalois Fb Fb' ∧ (∃ a : ℕ, Module.finrank Fb Fb' = l ^ a) ∧
      IsUnramifiedOffPlaces R.redSet Fb' ∧
      ∃ ψ : Fb' →+* IsLocalRing.ResidueField W,
        (∀ a : Fb, ψ (algebraMap Fb Fb' a) = ι a) ∧
        IsLocalRing.residue W b ∈ ψ.range := by
  classical
  obtain ⟨hl, hE, hl0, hC, -⟩ := hH
  have hlE : (l : E) ≠ 0 := TowerValuationRingUnique.natCast_ne_zero_of_residueField₂ l hl0
  have hbase : twBase E F A l := ⟨hE.1, R.Gr.fun_F, hC.2.2.2.2.1, hC.2.2.2.2.2, hl, hlE⟩
  obtain ⟨E', hEfin, hEgal, hEdeg, hEunr, hbE⟩ :=
    towerLayersDirected_main E F A l hbase (Set.range S) {((b : twT E F A l (Set.range S)) : A)}
      (fun x hx => by
        rw [Finset.mem_singleton] at hx; rw [hx]; exact (b : twT E F A l (Set.range S)).2)
  have := hEfin
  have := hEgal
  have hbE' : ((b : twT E F A l (Set.range S)) : A) ∈ E' := hbE _ (Finset.mem_singleton_self _)
  let _ : Algebra E A := ((algebraMap F A).comp (algebraMap E F)).toAlgebra
  have : IsScalarTower E F A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hunr : IsUnramifiedOffPlaces (Set.range S) E' :=
    (trivial_inertia_iff_unramified E F A l hE.1 R.Gr.fun_F hl hlE (Set.range S) E' hEfin hEgal hEdeg).1 hEunr
  have hEM : E' ≤ twT E F A l (Set.range S) := by
    unfold twT
    exact le_iSup_of_le (ι := {M : IntermediateField F A // FiniteDimensional F M ∧ IsGalois F M ∧
      (∃ a : ℕ, Module.finrank F M = l ^ a) ∧ twUnramOff E F A (Set.range S) M})
      (f := fun M => M.1) ⟨E', hEfin, hEgal, hEdeg, hEunr⟩ le_rfl
  obtain ⟨Fb', _, _, _, _, R', hcomap, -, -, huniq, hcompat, hfin, hgal, hdeg', hunr', -, -⟩ :=
    unramifiedTowerHasGoodReduction_holds E O F Fb (Set.range S) l hE hl hl0 R E' hEdeg hunr
  let j : E' →+* twT E F A l (Set.range S) := (IntermediateField.inclusion hEM).toRingHom
  have hjF : j.comp (algebraMap F E') = algebraMap F (twT E F A l (Set.range S)) := by
    ext a; rfl
  have hCD : W.comap j = R'.Gr.A := by
    apply huniq
    rw [ValuationSubring.comap_comap, hjF, hW]
  obtain ⟨ψ, hψ⟩ := exists_hom_residueField_comp_res R'.Gr.A W j hCD R'.Gr.res R'.Gr.res_surj R'.Gr.res_eq_zero
  refine ⟨Fb', inferInstance, inferInstance, inferInstance, inferInstance, hfin, hgal,
    ⟨hEdeg.choose, hdeg'.trans hEdeg.choose_spec⟩, hunr', ψ, fun a => ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := R.Gr.res_surj a
    have hmem' : algebraMap F E' (c : F) ∈ R'.Gr.A := by
      have : (c : F) ∈ R'.Gr.A.comap (algebraMap F E') := by rw [hcomap]; exact c.2
      exact this
    have h1 := hcompat _ c.2
    rw [Defs_red_mem _ c.2, Defs_red_mem _ hmem'] at h1
    rw [← h1, hψ, hι]
    rfl
  · have hc : (⟨((b : twT E F A l (Set.range S)) : A), hbE'⟩ : E') ∈ R'.Gr.A := by
      rw [← hCD]
      show j ⟨((b : twT E F A l (Set.range S)) : A), hbE'⟩ ∈ W
      exact b.2
    refine ⟨R'.Gr.res ⟨_, hc⟩, ?_⟩
    rw [hψ]
    rfl

end TowerResidueDescent
end G
end PadicSections
