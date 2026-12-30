import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineGroupQuotient.EmbeddingsFiniteSets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineGroupQuotient.RestrictionCompact

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.LocalLinesDensityOne
open scoped IntermediateField
noncomputable section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {pr : E →* AbsGaloisGroup₂ k} {ι : Kb k →+* Qb p} {N : Subgroup E} {KK : Type} [Field KK]
  [Algebra (Qb p) KK] {ac : Gam pr p ι →* RingAut KK} {t : KK} {m : ℕ} {x : Fin (m + 3) → E}
  {y : Fin (m + 2) → ℚ_[p]}

theorem exists_embedding_eq_comp_action (hT : IsGaloisFieldOverLine pr x p ι N ac t y) [CompactSpace E] (hc : Continuous pr) {R : Type} [Field R]
    (j φ : KK →+* R) (hφ : ∀ z ∈ (Qb p)⟮t⟯, φ z = j z) :
    ∃ g : Gam pr p ι, (g : E × padicAbsGaloisGroup p).2 = 1 ∧ ∀ z : KK, φ z = j (ac g z) := by
  haveI := gam_cpt pr ι hc
  have hs : IsCompact {g : Gam pr p ι | (g : E × padicAbsGaloisGroup p).2 = 1} := (isClosed_snd_eq_one pr ι).isCompact
  have hcl : ∀ z : KK, IsClosed {g : Gam pr p ι | φ z = j (ac g z)} := fun z ↦
    isClosed_eq_of_isLocallyConstant (IsLocallyConstant.const _) ((isLocallyConstant_fieldAction hT z).comp j)
  obtain ⟨g, hg1, hg2⟩ := hs.inter_iInter_nonempty _ hcl fun u ↦ by
    obtain ⟨g, hg, hgu⟩ := exists_embedding_eq_action_on_finset hT j φ hφ u
    exact ⟨g, hg, Set.mem_iInter₂.2 fun z hz ↦ hgu z hz⟩
  exact ⟨g, hg1, fun z ↦ Set.mem_iInter.1 hg2 z⟩

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
