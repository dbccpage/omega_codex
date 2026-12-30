import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerSpecialization.ResidueLifting
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
open PadicSections.B PadicSections.V

theorem towerResidueMapSurjective_of_unramified (hD : UnramifiedLTowerHasGoodReduction) (hU : UnramifiedLTowerLifts) (hUnr : TrivialInertiaIffUnramified) :
    TowerResidueMapSurjective := by
  intro l k F A Fb Ab _ _ _ _ _ _ _ O _ _ S R hS hb hb' V hV
  have hVc : V.comap (algebraMap F (twT k F A l S)) = R.Gr.A := (hV V).2 rfl
  have hlR : (l : IsLocalRing.ResidueField O) ≠ 0 := hb'.2.2.2.2.2
  obtain ⟨ψ0, hψ0⟩ := exists_hom_residueField_comp_res R.Gr.A V (algebraMap F (twT k F A l S)) hVc R.Gr.res
    R.Gr.res_surj R.Gr.res_eq_zero
  let _ : Algebra Fb (IsLocalRing.ResidueField V) := ψ0.toAlgebra
  have hDn := fun b => residue_mem_reduction_of_finite_layer hD hUnr R hS hb hlR V hVc ψ0 hψ0 b
  have halgκ : Algebra.IsAlgebraic Fb (IsLocalRing.ResidueField V) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨Fb', _, _, _, _, hfin, -, -, -, ψ, hψ, ⟨y, hy⟩⟩ := hDn b
    let ψA : Fb' →ₐ[Fb] IsLocalRing.ResidueField V := { toRingHom := ψ, commutes' := hψ }
    have : Algebra.IsAlgebraic Fb Fb' := Algebra.IsAlgebraic.of_finite Fb Fb'
    rw [← hy]
    exact (Algebra.IsAlgebraic.isAlgebraic y).algHom ψA
  have : IsAlgClosed Ab := hb'.2.2.1
  let Λ : IsLocalRing.ResidueField V →ₐ[Fb] Ab := IsAlgClosed.lift
  let r0 : V →+* Ab := Λ.toRingHom.comp (IsLocalRing.residue V)
  have hmemT : ∀ b : V, r0 b ∈ twT (IsLocalRing.ResidueField O) Fb Ab l R.redSet := by
    intro b
    obtain ⟨Fb', _, _, _, _, hfin, hgal, hdeg, hu, ψ, hψ, ⟨y, hy⟩⟩ := hDn b
    let ψA : Fb' →ₐ[Fb] IsLocalRing.ResidueField V := { toRingHom := ψ, commutes' := hψ }
    have hle := fieldRange_le_tower_of_unramified hUnr hb' Fb' hdeg hu (Λ.comp ψA)
    apply hle
    refine ⟨y, ?_⟩
    show Λ (ψ y) = Λ (IsLocalRing.residue V b)
    rw [hy]
  let r : V →+* twT (IsLocalRing.ResidueField O) Fb Ab l R.redSet := r0.codRestrict _ hmemT
  refine ⟨r, fun y => ?_, fun b => ?_, fun a b hab => ?_⟩
  · obtain ⟨b, hb2⟩ := residue_tower_surjective hD hU hUnr R hS hb hb' V hVc ψ0 hψ0 Λ.toRingHom
      (fun c => Λ.commutes c) y y.2
    exact ⟨b, Subtype.ext hb2⟩
  · have : r b = 0 ↔ IsLocalRing.residue V b = 0 := by
      constructor
      · intro h
        have h' : Λ (IsLocalRing.residue V b) = 0 := congrArg Subtype.val h
        exact (map_eq_zero_iff _ Λ.toRingHom.injective).1 h'
      · intro h
        apply Subtype.ext
        show Λ (IsLocalRing.residue V b) = 0
        rw [h, map_zero]
    rw [this, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  · have hav : algebraMap F (twT k F A l S) a ∈ V := by
      have h0 := b.2
      rw [hab] at h0
      exact h0
    have ha : a ∈ R.Gr.A := by
      rw [← hVc]
      exact hav
    have hb3 : b = ⟨algebraMap F (twT k F A l S) a, map_coe_mem_of_comap_eq hVc ⟨a, ha⟩⟩ := Subtype.ext hab
    apply Subtype.ext
    show Λ (IsLocalRing.residue V b) = _
    rw [hb3, ← hψ0 ⟨a, ha⟩, goodReduction_red_eq_res _ _ ha]
    exact Λ.commutes _

end PadicSections.G.FunctionFieldLanglands
