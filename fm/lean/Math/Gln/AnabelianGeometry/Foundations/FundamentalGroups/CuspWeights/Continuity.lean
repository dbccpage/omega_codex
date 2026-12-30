import Gln.AnabelianGeometry.Foundations.Statements.GraphsOfMaps.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums

section
variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]

theorem isClosed_fst_image_graph_preimage {D : Subgroup (HE.GK K)} (hD : IsClosed (D : Set (HE.GK K))) {f : HE.GK K → ℤ_[l]}
    (hf : ContinuousOn f D) {C : Subgroup (HE.GK K × HE.GK K)} (hC : IsClosed (C : Set (HE.GK K × HE.GK K)))
    {Z : Set ℤ_[l]} (hZ : IsClosed Z) :
    IsClosed (Prod.fst '' {q : HE.GK K × HE.GK K | q ∈ C ∧ q.2 ∈ D ∧ f q.2 ∈ Z}) := by
  have : CompactSpace (HE.GK K) := absoluteGaloisCompact_holds K
  have : T2Space (HE.GK K) := krullTopology_t2
  have h1 : IsClosed {q : HE.GK K × HE.GK K | q.2 ∈ D ∧ f q.2 ∈ Z} :=
    (hf.preimage_isClosed_of_isClosed hD hZ).preimage continuous_snd
  have h2 : IsClosed {q : HE.GK K × HE.GK K | q ∈ C ∧ q.2 ∈ D ∧ f q.2 ∈ Z} := hC.inter h1
  exact (h2.isCompact.image continuous_fst).isClosed

theorem continuousOn_of_closed_graph {G0 D : Subgroup (HE.GK K)} (hD : IsClosed (D : Set (HE.GK K))) {f : HE.GK K → ℤ_[l]}
    (hf : ContinuousOn f D) {C : Subgroup (HE.GK K × HE.GK K)} (hC : IsClosed (C : Set (HE.GK K × HE.GK K)))
    (e : HE.GK K → ℤ_[l]) (he : ∀ g ∈ G0, ∀ g', (g, g') ∈ C → g' ∈ D ∧ e g = f g')
    (hex : ∀ g ∈ G0, ∃ g', (g, g') ∈ C) : ContinuousOn e G0 := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
  intro Z hZ
  have key : Set.domRestrict (G0 : Set (HE.GK K)) e ⁻¹' Z = Subtype.val ⁻¹'
      (Prod.fst '' {q : HE.GK K × HE.GK K | q ∈ C ∧ q.2 ∈ D ∧ f q.2 ∈ Z}) := by
    ext ⟨x, hx⟩
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro hz
      change e x ∈ Z at hz
      obtain ⟨g', hg'⟩ := hex x hx
      obtain ⟨h1, h2⟩ := he x hx g' hg'
      exact ⟨(x, g'), ⟨hg', h1, h2 ▸ hz⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨hab, hb, hfb⟩, hax⟩
      simp only at hax
      subst hax
      show e a ∈ Z
      rw [(he a hx b hab).2]
      exact hfb
  rw [key]
  exact (isClosed_fst_image_graph_preimage l hD hf hC hZ).preimage continuous_subtype_val

end
end AffineCurveCorrespondences
end G
end PadicSections
