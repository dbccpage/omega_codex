import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.FrobeniusUnitRoots
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Correspondences.CoverCorrespondence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLQuotient.KernelUnderExtension

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

variable {K : Type} [Field K] (p l : ℕ)

theorem correspondence_restrict [Fact p.Prime] [CharP K p] {X Y Z Y' : Cv K} {C : Subgroup (HE.GK K × HE.GK K)}
    [FiniteDimensional K Z.F] [FiniteDimensional K Y'.F]
    (hC : Cor p l X Y C) (hZX : Z.G ≤ X.G) (hNn : GeometricProLKernelSet p l Y' = GeometricProLKernelSet p l Y)
    (hT : ∀ q ∈ C, q.1 ∈ Z.G → q.2 ∈ Y'.G) (hGd : ∀ w, Gd Z.F Z.S w → Gd X.F X.S w) :
    Cor p l Z Y' (C ⊓ Z.G.prod Y'.G) := by
  have : CompactSpace (HE.GK K) := absoluteGaloisCompact_holds K
  have hZo : IsOpen (Z.G : Set (HE.GK K)) := Z.F.fixingSubgroup_isOpen
  have hYo : IsOpen (Y'.G : Set (HE.GK K)) := Y'.F.fixingSubgroup_isOpen
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : IsClosed ((Z.G.prod Y'.G : Subgroup _) : Set (HE.GK K × HE.GK K)) := by
      rw [Subgroup.coe_prod]
      exact (Subgroup.isClosed_of_isOpen _ hZo).prod (Subgroup.isClosed_of_isOpen _ hYo)
    rw [Subgroup.coe_inf]
    exact hC.1.inter h1
  · intro g
    constructor
    · intro hg
      obtain ⟨g', hg'⟩ := (hC.2.1 g).1 (hZX hg)
      exact ⟨g', Subgroup.mem_inf.2 ⟨hg', Subgroup.mem_prod.2 ⟨hg, hT _ hg' hg⟩⟩⟩
    · rintro ⟨g', hq⟩
      exact (Subgroup.mem_prod.1 (Subgroup.mem_inf.1 hq).2).1
  · intro q hq
    have h := Subgroup.mem_inf.1 hq
    exact ⟨(Subgroup.mem_prod.1 h.2).2, (hC.2.2.1 q h.1).2⟩
  · have e : {g' : HE.GK K | ∃ g, (g, g') ∈ C ⊓ Z.G.prod Y'.G} =
        (((C ⊓ Z.G.prod ⊤).map (MonoidHom.snd (HE.GK K) (HE.GK K)) : Subgroup (HE.GK K)) : Set (HE.GK K)) := by
      ext g'
      simp only [Subgroup.coe_map, Set.mem_image, SetLike.mem_coe, MonoidHom.coe_snd]
      constructor
      · rintro ⟨g, hq⟩
        have h := Subgroup.mem_inf.1 hq
        exact ⟨(g, g'), Subgroup.mem_inf.2 ⟨h.1, Subgroup.mem_prod.2 ⟨(Subgroup.mem_prod.1 h.2).1, Subgroup.mem_top _⟩⟩, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        have h := Subgroup.mem_inf.1 hq
        have h1 : q.1 ∈ Z.G := (Subgroup.mem_prod.1 h.2).1
        exact ⟨q.1, Subgroup.mem_inf.2 ⟨h.1, Subgroup.mem_prod.2 ⟨h1, hT q h.1 h1⟩⟩⟩
    rw [e]
    apply isOpen_map_inf_of_isOpen C _ _ continuous_snd hC.1
    · rw [Subgroup.coe_prod]; exact hZo.prod isOpen_univ
    · exact isOpen_map_snd_correspondence p l hC
  · intro g'
    constructor
    · intro hq
      rw [hNn]; exact (hC.2.2.2.2.1 g').1 (Subgroup.mem_inf.1 hq).1
    · intro h
      rw [hNn] at h
      have hq := (hC.2.2.2.2.1 g').2 h
      exact Subgroup.mem_inf.2 ⟨hq, Subgroup.mem_prod.2 ⟨Z.G.one_mem, hT _ hq Z.G.one_mem⟩⟩
  · intro w hw i hi hin
    exact Subgroup.mem_inf.2 ⟨hC.2.2.2.2.2 w (hGd w hw) i (hZX hi) hin, Subgroup.mem_prod.2 ⟨hi, Y'.G.one_mem⟩⟩

end AffineCurveCorrespondences
end G
end PadicSections

end
