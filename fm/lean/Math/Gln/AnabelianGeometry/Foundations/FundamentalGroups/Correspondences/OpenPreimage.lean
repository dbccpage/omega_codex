import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Correspondences.AdmissiblePreimage

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ)

theorem isOpen_map_snd_correspondence {X Y : Cv K} {C : Subgroup (HE.GK K × HE.GK K)} (hC : Cor p l X Y C) :
    IsOpen ((C.map (MonoidHom.snd (HE.GK K) (HE.GK K)) : Subgroup (HE.GK K)) : Set (HE.GK K)) := by
  have e : ((C.map (MonoidHom.snd (HE.GK K) (HE.GK K)) : Subgroup (HE.GK K)) : Set (HE.GK K)) =
      {g' | ∃ g, (g, g') ∈ C} := by
    ext g'
    simp only [Subgroup.coe_map, Set.mem_image, SetLike.mem_coe, MonoidHom.coe_snd, Set.mem_setOf_eq]
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨q.1, hq⟩
    · rintro ⟨g, hg⟩; exact ⟨(g, g'), hg, rfl⟩
  rw [e]; exact hC.2.2.2.1

theorem isOpen_correspondence_preimage {X Y : Cv K} {C : Subgroup (HE.GK K × HE.GK K)} (hC : Cor p l X Y C)
    (hX : FiniteDimensional K X.F) {U : Subgroup (HE.GK K)} (hU : IsOpen (U : Set (HE.GK K))) :
    IsOpen (((C ⊓ (⊤ : Subgroup (HE.GK K)).prod U).map (MonoidHom.fst (HE.GK K) (HE.GK K)) :
      Subgroup (HE.GK K)) : Set (HE.GK K)) := by
  have : CompactSpace (HE.GK K) := absoluteGaloisCompact_holds K
  apply isOpen_map_inf_of_isOpen C _ _ continuous_fst hC.1
  · rw [Subgroup.coe_prod]; exact isOpen_univ.prod hU
  · rw [map_fst_correspondence_eq_group p l hC]; exact X.F.fixingSubgroup_isOpen

theorem mem_correspondence_preimage_iff {C : Subgroup (HE.GK K × HE.GK K)} {U : Subgroup (HE.GK K)} (g : HE.GK K) :
    g ∈ (C ⊓ (⊤ : Subgroup (HE.GK K)).prod U).map (MonoidHom.fst (HE.GK K) (HE.GK K)) ↔
      ∃ a ∈ U, (g, a) ∈ C := by
  simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_prod, Subgroup.mem_top, true_and,
    MonoidHom.coe_fst]
  constructor
  · rintro ⟨q, ⟨hq, hqU⟩, rfl⟩
    exact ⟨q.2, hqU, hq⟩
  · rintro ⟨a, ha, hga⟩
    exact ⟨(g, a), ⟨hga, ha⟩, rfl⟩


end AffineCurveCorrespondences
end G
end PadicSections
