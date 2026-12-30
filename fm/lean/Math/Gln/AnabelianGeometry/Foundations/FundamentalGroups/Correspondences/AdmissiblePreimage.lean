import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLQuotient.KernelFixesConstants
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.OpenSubgroups.OpenImage
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ)

theorem map_fst_correspondence_eq_group {X Y : Cv K} {C : Subgroup (HE.GK K × HE.GK K)} (hC : Cor p l X Y C) :
    ((C.map (MonoidHom.fst (HE.GK K) (HE.GK K)) : Subgroup (HE.GK K)) : Set (HE.GK K)) = X.G := by
  ext g
  simp only [Subgroup.coe_map, Set.mem_image, SetLike.mem_coe, MonoidHom.coe_fst]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (hC.2.1 q.1).2 ⟨q.2, hq⟩
  · intro hg
    obtain ⟨g', hg'⟩ := (hC.2.1 g).1 hg
    exact ⟨(g, g'), hg', rfl⟩

theorem isAdmissibleSubgroup_correspondence_preimage {X Y : Cv K} {C : Subgroup (HE.GK K × HE.GK K)} (hC : Cor p l X Y C)
    (hX : FiniteDimensional K X.F) {U : Subgroup (HE.GK K)} (hU : IsAdmissibleSubgroup p l Y U) :
    IsAdmissibleSubgroup p l X ((C ⊓ (⊤ : Subgroup (HE.GK K)).prod U).map (MonoidHom.fst (HE.GK K) (HE.GK K))) := by
  have : CompactSpace (HE.GK K) := absoluteGaloisCompact_holds K
  have hmem : ∀ g, g ∈ (C ⊓ (⊤ : Subgroup (HE.GK K)).prod U).map (MonoidHom.fst (HE.GK K) (HE.GK K)) ↔
      ∃ a ∈ U, (g, a) ∈ C := by
    intro g
    simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_prod, Subgroup.mem_top, true_and,
      MonoidHom.coe_fst]
    constructor
    · rintro ⟨q, ⟨hq, hqU⟩, rfl⟩
      exact ⟨q.2, hqU, hq⟩
    · rintro ⟨a, ha, hga⟩
      exact ⟨(g, a), ⟨hga, ha⟩, rfl⟩
  obtain ⟨u1, u2, u3, u4, u5⟩ := hU
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply isOpen_map_inf_of_isOpen C _ _ continuous_fst hC.1
    · rw [Subgroup.coe_prod]; exact isOpen_univ.prod u1
    · rw [map_fst_correspondence_eq_group p l hC]; exact X.F.fixingSubgroup_isOpen
  · intro g hg
    obtain ⟨a, _, hga⟩ := (hmem g).1 hg
    exact (hC.2.1 g).2 ⟨a, hga⟩
  · intro h hh u hu
    obtain ⟨a, ha, hua⟩ := (hmem u).1 hu
    obtain ⟨b, hb⟩ := (hC.2.1 h).1 hh
    have hbY := (hC.2.2.1 _ hb).1
    refine (hmem _).2 ⟨b * a * b⁻¹, u3 b hbY a ha, ?_⟩
    have := C.mul_mem (C.mul_mem hb hua) (C.inv_mem hb)
    simpa using this
  · intro w hw i hi hin
    exact (hmem i).2 ⟨1, U.one_mem, hC.2.2.2.2.2 w hw i hi hin⟩
  · intro h hh
    obtain ⟨b, hb⟩ := (hC.2.1 h).1 hh.1
    have hb2 := hC.2.2.1 _ hb
    have hbar : b ∈ HE.barPart (K := K) p Y.G :=
      ⟨hb2.1, fun x hx => by rw [← hb2.2 x hx]; exact hh.2 x hx⟩
    obtain ⟨e, he⟩ := u5 b hbar
    refine ⟨e, (hmem _).2 ⟨b ^ l ^ e, he, ?_⟩⟩
    have := C.pow_mem hb (l ^ e)
    simpa using this

end AffineCurveCorrespondences
end G
end PadicSections
