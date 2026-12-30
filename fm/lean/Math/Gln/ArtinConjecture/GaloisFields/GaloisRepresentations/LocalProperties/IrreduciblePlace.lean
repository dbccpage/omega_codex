import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalProperties.RamificationAwayFromP
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalProperties.WeilToDecompositionGroup
set_option autoImplicit false
open scoped NumberField Classical
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.BMid
noncomputable section
namespace ArtinGaloisProofs.FormLocalProperties

variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2}

theorem wd_iso_refl {x : LocalCorrespondence.LF} {n : ℕ} (V : LocalCorrespondence.WD x n) : V.Iso V := ⟨1, by simp, fun w => by simp⟩

theorem part6 (hAD : ArtinGalois.AutomorphyLiftingGlobalData.AutomorphicFormsCorrespondence) (hRL : ArtinGalois.AutomorphyLiftingGlobalData.RecLoc) (d4 : I4 d3) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∉ P ∧ AutomorphyLiftingStatement.loc d2.k P ≤ Gal d2.k' ∧ AutomorphyLiftingStatement.Irr (AutomorphyLiftingStatement.loc d2.k P) d4.r ∧
      ∃ S : Finset (Matrix (Fin d4.f.n) (Fin d4.f.n) (Ql p)), ∀ g ∈ AutomorphyLiftingStatement.loc d2.k P, ∃ s ∈ S, ∃ c : Ql p,
        (d4.r g).val = c • s := by
  haveI := d4.cm
  have hl := d4.linked
  obtain ⟨P, hP, hp, hfix, hsc⟩ := hl.sc2
  obtain ⟨v, hv⟩ := ArtinGaloisProofs.B3low.exists_place_under_of_isMaximal d2.k hP
  obtain ⟨a, ε, rc, σ, hL, hσ, hN, hWD⟩ := loc_off hAD d4 v (p_not_mem hv hp)
  have hV : (rc _ _ σ).Irr := ((hRL d2.k d4.f.n d4.f.φ v d4.f.pos d4.f.cusp hl.pol.1).2 a ε rc hL (rc _ _ σ)
    ⟨σ, hσ, wd_iso_refl _⟩).2.2 (hsc v hv)
  obtain ⟨hirr, hS⟩ := sc_place (isRep d4) hWD hN hV hP hv
  exact ⟨P, hP, hp, loc_le hfix, hirr, hS⟩

end ArtinGaloisProofs.FormLocalProperties
