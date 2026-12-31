import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Component
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
variable {p : ℕ} [Fact p.Prime]

theorem comp_connects : ST.comp_connects (p := p) := by
  intro C w 𝒦 _ E X ρ hX U U' hc hU
  obtain ⟨E', hE', B, ρ', hl, hcr, hUU⟩ := hc E X.fd
  obtain ⟨b, hb⟩ := hUU U (Or.inl rfl)
  obtain ⟨b', hb'⟩ := hUU U' (Or.inr rfl)
  obtain ⟨x, hx⟩ := hU
  have hB : ∀ b : B.Pt, ArtinAllFields.EF.EveryFieldAutomorphy.IsCrys 𝒦 (ArtinAllFields.EF.EveryFieldAutomorphy.hodge C w) (toL (pt ρ' b)) := by
    intro b₁
    obtain ⟨V, ⟨hC, hT⟩, hV⟩ := hcr b₁
    have e : ∀ g ∈ 𝒦.fixingSubgroup, toL (pt ρ' b₁) g = V g := by
      intro g hg
      have hh : pt ρ' b₁ ⟨g, hg⟩ = (V g).val := hV ⟨g, hg⟩
      have hu : IsUnit (pt ρ' b₁ ⟨g, hg⟩).det := by
        rw [hh]; exact (Matrix.isUnit_iff_isUnit_det _).1 (V g).isUnit
      apply Units.ext
      simp only [toL, dif_pos hg, dif_pos hu]
      exact hh
    obtain ⟨⟨ho, hm, hcont⟩, W, hW⟩ := hC
    refine ⟨⟨⟨ho, fun a ha c hc => ?_, hcont.congr fun g hg => ?_⟩, W, fun g hg => ?_⟩, fun γ i => ?_⟩
    · rw [e _ (mul_mem ha hc), e a ha, e c hc, hm a ha c hc]
    · exact congrArg Units.val (e g hg)
    · have h1 := hW g hg
      unfold PadicHodge.act at h1 ⊢
      rw [e g hg]
      exact h1
    · have hs : PadicHodge.HodgeTateSpace 𝒦.fixingSubgroup (toL (pt ρ' b₁)) γ i = PadicHodge.HodgeTateSpace 𝒦.fixingSubgroup V γ i := by
        ext y
        exact and_congr_left fun _ => forall₂_congr fun g hg => by rw [e g hg]
      rw [hs]
      exact hT γ i
  obtain ⟨x', hx'⟩ := hX.max E' hE' B ρ' hl hB ⟨b, x, (funext hb).trans hx.symm⟩ b'
  exact ⟨x', hx'.symm.trans (funext hb')⟩

end ArtinAllFieldsProofs.CrystallinePath
