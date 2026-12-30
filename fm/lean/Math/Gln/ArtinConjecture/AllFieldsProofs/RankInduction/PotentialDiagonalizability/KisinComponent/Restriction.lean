import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.Defs
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem restrict (𝒦 𝒦' : PField p) (h : 𝒦 ≤ 𝒦') (hf : FiniteDimensional ℚ_[p] 𝒦') (m : PadicAbsoluteGaloisGroup₂ p → Fin n → ℤ)
    (V : PadicHodge.LRep p n) (hV : IsCrys 𝒦 m V) : IsCrys 𝒦' m V ∧ PadicHodge.DeR 𝒦'.fixingSubgroup V := by
  obtain ⟨hC, hHT⟩ := hV
  have L := PadicHodge.local_admissibility_laws p
  have hOpen : IsOpen (𝒦'.fixingSubgroup : Set (PadicHodge.Γ p)) := IntermediateField.fixingSubgroup_isOpen 𝒦'
  have hR := L.res n 𝒦.fixingSubgroup 𝒦'.fixingSubgroup V V 1 1 hOpen
    (fun g hg => by
      simpa using (IntermediateField.fixingSubgroup_antitone h hg))
    (fun g _ => by simp)
  obtain ⟨hCr, _, _, hHTr, _⟩ := hR
  have hD : PadicHodge.DeR 𝒦.fixingSubgroup V := L.cris_dR n _ V hC
  have hL : PadicHodge.IsHodgeTateLocal 𝒦.fixingSubgroup V := L.hodgeTateOfDeRham n _ V hD
  obtain ⟨_, hHTiff⟩ := hHTr hL
  have hC' : PadicHodge.Crys 𝒦'.fixingSubgroup V := hCr hC
  refine ⟨⟨hC', fun γ => ?_⟩, L.cris_dR n _ V hC'⟩
  exact (hHTiff γ _).1 (by rw [mul_one]; exact hHT γ)

end ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
