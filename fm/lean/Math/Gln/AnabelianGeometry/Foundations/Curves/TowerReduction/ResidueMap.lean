import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TowerReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.TowerReduction.ResiduesFromFiniteLayers
import Gln.AnabelianGeometry.Foundations.Curves.TowerReduction.ResidueMapSurjective
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionResidue.ReducedLayerImage

noncomputable section
namespace PadicSections
namespace G
namespace TowerResidueMap

open PadicSections.B PadicSections.V

theorem main : TowerReductionParts.TransportAuxiliaryStatement := by
  classical
  intro l n g E F A _ _ _ _ _ O S Fb _ _ R hH W hW hWu Sb hSb hred
  obtain ⟨ι, hι⟩ := exists_hom_residueField_comp_res R.Gr.A W (algebraMap F (twT E F A l (Set.range S))) hW
    R.Gr.res R.Gr.res_surj R.Gr.res_eq_zero
  have hDn := fun b => TowerResidueDescent.dn hH W hW ι hι b
  let _ : Algebra Fb (IsLocalRing.ResidueField W) := ι.toAlgebra
  have halgκ : Algebra.IsAlgebraic Fb (IsLocalRing.ResidueField W) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨Fb', _, _, _, _, hfin, -, -, -, ψ, hψ, ⟨y, hy⟩⟩ := hDn b
    have := hfin
    let ψA : Fb' →ₐ[Fb] IsLocalRing.ResidueField W := { toRingHom := ψ, commutes' := hψ }
    have : Algebra.IsAlgebraic Fb Fb' := Algebra.IsAlgebraic.of_finite Fb Fb'
    rw [← hy]
    exact (Algebra.IsAlgebraic.isAlgebraic y).algHom ψA
  let Λ : IsLocalRing.ResidueField W →ₐ[Fb] AlgebraicClosure Fb := IsAlgClosed.lift
  let r0 : W →+* AlgebraicClosure Fb := Λ.toRingHom.comp (IsLocalRing.residue W)
  have hmemT : ∀ b : W,
      r0 b ∈ twT (IsLocalRing.ResidueField O) Fb (AlgebraicClosure Fb) l (Set.range Sb) := by
    intro b
    obtain ⟨Fb', _, _, _, _, hfin, hgal, hdeg, hu, ψ, hψ, ⟨y, hy⟩⟩ := hDn b
    have := hfin
    have := hgal
    let ψA : Fb' →ₐ[Fb] IsLocalRing.ResidueField W := { toRingHom := ψ, commutes' := hψ }
    have hle := fieldRange_le_twT_of_unramified trivial_inertia_iff_unramified (k := IsLocalRing.ResidueField O) hH.hE.2.2.1
      R.Gr.isFunField_reduction l hH.hl hH.hl0 (fun b => ⟨b, rfl⟩) (Set.range Sb) R.redSet
      (fun U hU => by rw [hred] at hU; exact hU) Fb' hdeg hu (Λ.comp ψA)
    apply hle
    refine ⟨y, ?_⟩
    show Λ (ψ y) = Λ (IsLocalRing.residue W b)
    rw [hy]
  let r : W →+* twT (IsLocalRing.ResidueField O) Fb (AlgebraicClosure Fb) l (Set.range Sb) :=
    r0.codRestrict _ hmemT
  refine ⟨r, fun y => ?_, fun b => ?_, fun x h => ?_⟩
  · obtain ⟨b, hb⟩ := TowerResidueSurjective.up hH W hW ι hι Sb hred Λ.toRingHom (fun a => Λ.commutes a) y y.2
    exact ⟨b, Subtype.ext hb⟩
  · have : r b = 0 ↔ IsLocalRing.residue W b = 0 := by
      constructor
      · intro h
        have h' : Λ (IsLocalRing.residue W b) = 0 := congrArg Subtype.val h
        exact (map_eq_zero_iff _ Λ.toRingHom.injective).1 h'
      · intro h
        apply Subtype.ext
        show Λ (IsLocalRing.residue W b) = 0
        rw [h, map_zero]
    rw [this, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  · have hx : x ∈ R.Gr.A := by
      have : x ∈ W.comap (algebraMap F _) := h
      rwa [hW] at this
    apply Subtype.ext
    rw [Defs_red_mem _ hx]
    show Λ (IsLocalRing.residue W ⟨_, h⟩) =
      algebraMap Fb (AlgebraicClosure Fb) (R.Gr.res ⟨x, hx⟩)
    rw [← Λ.commutes]
    congr 1
    exact (hι ⟨x, hx⟩).symm

end TowerResidueMap
end G
end PadicSections
