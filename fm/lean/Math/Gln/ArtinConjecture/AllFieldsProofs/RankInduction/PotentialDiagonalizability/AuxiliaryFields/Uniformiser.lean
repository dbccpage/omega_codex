import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.Defs
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.AuxiliaryFieldChoice
variable {p : ℕ} [Fact p.Prime]

theorem exists_unif (𝒦 : PField p) (h : Plain 𝒦) : ∃ (π : PadicAlgCl p) (x : PadicHodge.Fl p),
    IsUnifL 𝒦 π ∧ ((PreTilt.untilt x : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) = (π : ℂ_[p]) := by
  have hF : FiniteDimensional ℚ_[p] 𝒦 := h.fd
  obtain ⟨π, h1, h2, h3, h4⟩ := PadicHodge.ex_unif 𝒦
  obtain ⟨x, hx⟩ := PadicHodge.untilt_surj (p := p) ⟨(π : ℂ_[p]),
    (PadicHodge.mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rw [PadicComplex.norm_extends]; exact h3.le)⟩
  exact ⟨π, x, ⟨h1, norm_pos_iff.2 h2, h3, h4⟩, by rw [hx]⟩

end ArtinAllFieldsProofs.PotentialDiagonalisability
