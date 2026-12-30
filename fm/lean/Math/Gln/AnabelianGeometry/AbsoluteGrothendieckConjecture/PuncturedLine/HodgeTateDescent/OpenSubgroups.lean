import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.HodgeTateDescent.TwistedAction
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic

namespace AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
noncomputable section
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology

variable {p : ℕ} [Fact p.Prime] {G1 : Subgroup (padicAbsGaloisGroup p)} {F : Type} [Group F] [TopologicalSpace F]

def subgroupStabilizerOfAction₂ (ρ1 : G1 →* MulAut F) (V : Subgroup F) : Subgroup G1 where
  carrier := {σ | ∀ u, ρ1 σ u ∈ V ↔ u ∈ V}
  mul_mem' := by
    intro a b ha hb u
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, MulAut.mul_apply, ha, hb]
  one_mem' := by intro u; simp
  inv_mem' := by
    intro a ha u
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [← ha (ρ1 a⁻¹ u), map_inv, MulAut.inv_apply, MulEquiv.apply_symm_apply]

theorem isOpen_subgroupStabilizerOfAction [CompactSpace F] [IsTopologicalGroup F] (ρ1 : G1 →* MulAut F)
    (hcont : Continuous fun q : G1 × F => ρ1 q.1 q.2) (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    IsOpen (subgroupStabilizerOfAction₂ ρ1 V : Set G1) := by
  have hVc : IsCompact (V : Set F) := (Subgroup.isClosed_of_isOpen V hV).isCompact
  let R : C(G1 × F, F) := ⟨fun q => ρ1 q.1 q.2, hcont⟩
  have hW1 : IsOpen {σ : G1 | Set.MapsTo (ρ1 σ) V V} :=
    (ContinuousMap.isOpen_setOfPred_mapsTo hVc hV).preimage R.curry.continuous
  have hW2 : IsOpen {σ : G1 | Set.MapsTo (ρ1 σ⁻¹) V V} := hW1.preimage continuous_inv
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
    ((hW1.inter hW2).mem_nhds ⟨fun u hu => by simpa using hu, fun u hu => by simpa using hu⟩) ?_)
  rintro σ ⟨h1, h2⟩ u
  refine ⟨fun h => ?_, fun h => h1 h⟩
  have := h2 h
  simpa [map_inv] using this

theorem exists_isOpen_subgroup_inter_inertia_le (H : Subgroup (padicInertiaSubgroup p)) (hHo : IsOpen (H : Set (padicInertiaSubgroup p))) :
    ∃ O : Subgroup (padicAbsGaloisGroup p), IsOpen (O : Set (padicAbsGaloisGroup p)) ∧
      ∀ σ ∈ O, ∀ h : σ ∈ padicInertiaSubgroup p, (⟨σ, h⟩ : padicInertiaSubgroup p) ∈ H := by
  obtain ⟨U, hU, hUH⟩ := isOpen_induced_iff.mp hHo
  have h1 : (1 : padicAbsGaloisGroup p) ∈ U := by
    have : (1 : padicInertiaSubgroup p) ∈ (H : Set (padicInertiaSubgroup p)) := H.one_mem
    rw [← hUH] at this; exact this
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1
  refine ⟨N.toOpenSubgroup.toSubgroup, N.toOpenSubgroup.isOpen, fun σ hσ h => ?_⟩
  have : (⟨σ, h⟩ : padicInertiaSubgroup p) ∈ (Subtype.val ⁻¹' U : Set (padicInertiaSubgroup p)) := hN hσ
  rw [hUH] at this; exact this

end
end AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
