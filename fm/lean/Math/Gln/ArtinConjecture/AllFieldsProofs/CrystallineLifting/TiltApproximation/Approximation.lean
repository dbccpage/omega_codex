import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.FrobeniusOccurrence
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.PotentialDiagonalisabilityDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.FieldLemmas
noncomputable section
namespace ThetaMeasures.CrystallinePath
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem exists_approx (𝒦 : PField p) (h : KPlain 𝒦) (κ m : ℕ) :
    ∃ 𝒦' : PField p, IsGaloisTower₂ 𝒦 𝒦' ∧ Plain 𝒦' ∧ HasApprox 𝒦' κ m := by
  have h5 : ArtinAllFieldsProofs.AuxiliaryFieldChoice.CompatibleRootsHypotheses 𝒦 (p : PadicAlgCl p) (PadicHodge.pb p) :=
    ⟨Or.inl rfl, by rw [PadicHodge.untilt_pb_eq_p]; simp, ⟨h.toPlain, h.kummer⟩⟩
  obtain ⟨M, hM, hD⟩ := lemma5 𝒦 (p : PadicAlgCl p) (PadicHodge.pb p) h5
  obtain ⟨a, ha, r, d, hr⟩ := hD.tm κ m
  obtain ⟨𝒦', hT, hP, -, ha'⟩ := hM.towers a ha
  exact ⟨𝒦', hT, hP, a, ha', r, d, hr⟩

end ThetaMeasures.CrystallinePath
