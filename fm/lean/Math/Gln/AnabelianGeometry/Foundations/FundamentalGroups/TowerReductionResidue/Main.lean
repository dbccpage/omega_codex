import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionResidue.ResidueFromLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionResidue.ReducedLayerImage
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionResidue.ResidueSurjective

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

theorem tower_residue_map_exists_of_parts (hC : ConstantReductionRankOne) (hEx : ConstantGenericPlacesExist) (hUnr : TrivialInertiaIffUnramified)
    (hDir : TowerLayersDirected) (hUp : UnramifiedLTowerLifts) : TowerResidueMapExists := by
  classical
  intro k L A F AA _ _ _ _ _ _ _ _ _ _ _ _ l hb hAA halg hl hl0 S z hS hz O _ hO hc G hGL R
    hRG B hB hBu
  have hb0 := hb
  obtain ⟨hkc0, hLf, hAc, hLA, hkc, hli, hgen⟩ := hb
  have : IsAlgClosed A := hAc
  obtain ⟨hset, hkO, hres⟩ := rank_one_over_place k L A hkc0 hLf hAc hLA O z hO
  have hlR : (l : IsLocalRing.ResidueField O) ≠ 0 := by
    intro h; apply hl0
    have : algebraMap k L (l : k) = 0 := by
      rw [map_natCast, ← map_natCast (algebraMap (IsLocalRing.ResidueField O) L), h, map_zero]
    exact (map_eq_zero_iff _ (algebraMap k L).injective).1 this
  have hKk : ∀ b : IsLocalRing.ResidueField O, ∃ c : k,
      algebraMap (IsLocalRing.ResidueField O) L b = algebraMap k L c := by
    intro b
    obtain ⟨c, h, rfl⟩ := hres b
    exact ⟨c, hc c h⟩
  have hRS := reduction_constantGenericPlaces_set hC hEx hb0 S z O hO hc G hGL R hRG
  have hf := comp_algebraMap_mem_of_comap_eq B hB (fun a => (hGL a).1)
  let ι := ResidueCompRingHom B _ hf
  let _ : Algebra L (IsLocalRing.ResidueField B) := ι.toAlgebra
  have hDn := fun b => residue_from_finite_layer hUnr hDir hb0 hAA halg hl hl0 hO hGL R hRG B hB b
  have halgκ : Algebra.IsAlgebraic L (IsLocalRing.ResidueField B) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨Fb', _, _, _, _, hfin, -, -, -, ψ, hψ, ⟨y, hy⟩⟩ := hDn b
    let ψA : Fb' →ₐ[L] IsLocalRing.ResidueField B := { toRingHom := ψ, commutes' := hψ }
    have : Algebra.IsAlgebraic L Fb' := Algebra.IsAlgebraic.of_finite L Fb'
    rw [← hy]
    exact (Algebra.IsAlgebraic.isAlgebraic y).algHom ψA
  let Λ : IsLocalRing.ResidueField B →ₐ[L] A := IsAlgClosed.lift
  let r0 : B →+* A := Λ.toRingHom.comp (IsLocalRing.residue B)
  have hmemT : ∀ b : B, r0 b ∈ twT k L A l (insert z S) := by
    intro b
    obtain ⟨Fb', _, _, _, _, hfin, hgal, hdeg, hu, ψ, hψ, ⟨y, hy⟩⟩ := hDn b
    let ψA : Fb' →ₐ[L] IsLocalRing.ResidueField B := { toRingHom := ψ, commutes' := hψ }
    have hle := fieldRange_le_twT_of_unramified hUnr hset.2.2.1 G.isFunField_reduction l hl hlR hKk (insert z S) R.redSet
      (fun U hU => (hRS U).2 hU) Fb' hdeg hu (Λ.comp ψA)
    apply hle
    refine ⟨y, ?_⟩
    show Λ (ψ y) = Λ (IsLocalRing.residue B b)
    rw [hy]
  let r : B →+* twT k L A l (insert z S) := r0.codRestrict _ hmemT
  refine ⟨r, fun y => ?_, fun b => ?_, fun a => ⟨hf a, ?_⟩⟩
  · obtain ⟨b, hb⟩ := tower_mem_image_residue hC hEx hUnr hDir hUp hb0 hAA hl hl0 hO hc hGL R hRG B hB
      Λ.toRingHom (fun a => Λ.commutes a) y y.2
    exact ⟨b, Subtype.ext hb⟩
  · have : r b = 0 ↔ IsLocalRing.residue B b = 0 := by
      constructor
      · intro h
        have h' : Λ (IsLocalRing.residue B b) = 0 := congrArg Subtype.val h
        exact (map_eq_zero_iff _ Λ.toRingHom.injective).1 h'
      · intro h
        apply Subtype.ext
        show Λ (IsLocalRing.residue B b) = 0
        rw [h, map_zero]
    rw [this, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  · apply Subtype.ext
    show Λ (ι a) = algebraMap L A a
    exact Λ.commutes a

end G
end PadicSections
