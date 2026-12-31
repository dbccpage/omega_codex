import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LocalFrobeniusElements
variable {p : ℕ} [Fact p.Prime]

theorem hasHodgeTate_restrict_of_crys {n : ℕ} {H H' : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n} {γ : PadicHodge.Γ p} {M : Multiset ℤ}
    (hc : PadicHodge.Crys H ρ) (h : PadicHodge.HasHT H ρ γ M) (le : H' ≤ H) (ho : IsOpen (H' : Set (PadicHodge.Γ p))) :
    PadicHodge.HasHT H' ρ γ M := by
  have hT : PadicHodge.IsHodgeTateLocal H ρ := (PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham _ _ _ ((PadicHodge.local_admissibility_laws p).cris_dR _ _ _ hc)
  obtain ⟨-, -, -, c, -⟩ := (PadicHodge.local_admissibility_laws p).res n H H' ρ ρ 1 1 ho (fun g hg => by simpa using le hg)
    (fun g _ => by simp)
  exact (by simpa using (c hT).2 γ M : PadicHodge.HasHT H ρ γ M ↔ PadicHodge.HasHT H' ρ γ M).1 h

end ArtinAllFieldsProofs.LocalFrobeniusElements
