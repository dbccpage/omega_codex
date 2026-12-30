import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.HodgeTateUniqueness
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem hodgeTate_multiset_unique {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n} {γ : PadicHodge.Γ p} {M M' : Multiset ℤ}
    (h : PadicHodge.HasHT H ρ γ M) (h' : PadicHodge.HasHT H ρ γ M') : M = M' :=
  Multiset.ext.2 fun i => (h i).trans (h' i).symm

theorem conj_keep {H : Subgroup (PadicHodge.Γ p)} {ρ ρ' : PadicHodge.LRep p n} (X : GL (Fin n) (PadicHodge.Qp p)) (hc : PadicHodge.Crys H ρ)
    (e : ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹) (hdR : PadicHodge.DeR H ρ) :
    PadicHodge.DeR H ρ' ∧ ∀ γ M, PadicHodge.HasHT H ρ' γ M → PadicHodge.HasHT H ρ γ M := by
  have r := PadicHodge.local_properties_restrict_iso (H := H) (PadicHodge.local_admissibility_laws p) hc.1.1 le_rfl e
  refine ⟨r.2.2.1 hdR, fun γ M hM => ?_⟩
  exact ((r.2.2.2.1 ((PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham n H ρ hdR)).2 γ M).2 hM

end ArtinAllFieldsProofs.HodgeTateUniqueness
