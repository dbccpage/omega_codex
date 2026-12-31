import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.ConjugateFamilies.Bounds
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineConnection.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiagonalConjugationBounds

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem connect_conj {k : CharactersWithLocalConditions.Fld} {P : Ideal CharactersWithLocalConditions.Zb} (hA : ArtinGalois.Loc.IsPadicPlace p k P) {ρ ρ' : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol p)}
    (X X' : GL (Fin n) (AutomorphyLiftingStatement.Ol p)) (h : ArtinGalois.Loc.Connect k P ρ ρ') : ArtinGalois.Loc.Connect k P (LocalLiftingRing.cj X ρ) (LocalLiftingRing.cj X' ρ') :=
  (ArtinGalois.Loc.approxRelationFacts_holds : ArtinGalois.Loc.ApproxFacts).res p n k k P ρ ρ' X X' hA le_rfl hA.1 h

theorem transport (H : Subgroup (PadicHodge.Γ p)) (ρ : PadicHodge.LRep p n) (Y : GL (Fin n) (PadicHodge.Qp p)) (hc : PadicHodge.Crys H ρ)
    (hreg : ∀ γ M, PadicHodge.HasHT H ρ γ M → M.Nodup) :
    PadicHodge.Crys H (fun g => Y * ρ g * Y⁻¹) ∧ ∀ γ M, PadicHodge.HasHT H (fun g => Y * ρ g * Y⁻¹) γ M → M.Nodup := by
  have hL := PadicHodge.local_admissibility_laws p
  have hH : IsOpen (H : Set (PadicHodge.Γ p)) := hc.1.1
  obtain ⟨h1, -, -, h4, -⟩ := hL.res n H H ρ (fun g => Y * ρ g * Y⁻¹) Y 1 hH (fun g hg => by simpa using hg)
    (fun g _ => by simp)
  have hHT : PadicHodge.IsHodgeTateLocal H ρ := hL.hodgeTateOfDeRham n H ρ (hL.cris_dR n H ρ hc)
  refine ⟨h1 hc, fun γ M hM => hreg γ M ?_⟩
  have := ((h4 hHT).2 γ M).2 hM
  simpa using this

end ArtinAllFieldsProofs.DiagonalConjugationBounds
