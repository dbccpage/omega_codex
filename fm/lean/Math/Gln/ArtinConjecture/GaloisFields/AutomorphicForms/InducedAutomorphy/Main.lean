import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InducedAutomorphy.Semisimple
set_option autoImplicit false
open scoped NumberField
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.BMid
noncomputable section

theorem ArtinGalois.AutomorphyLiftingGlobalData.inducedAutomorphyOfReciprocity_holds : ArtinGalois.AutomorphyLiftingGlobalData.InducedAutomorphyOfReciprocity := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.InducedAutomorphyOfReciprocity
  intro hR hSI p _ d1 d2 d3 κ F Mf r ψ s hκ hkp hTR _ _ hrep hcsd hstep hcyc hcos hψ hdr hiso
  have B := RegularReciprocity.basic
  have fdK : RegularReciprocity.IsFiniteOverRat (d2.k ⊔ F) := inferInstance
  have fdF : RegularReciprocity.IsFiniteOverRat F := ((B.gal.1 F (d2.k ⊔ F)).2.2.2 fdK le_sup_right).1
  have fdkf : RegularReciprocity.IsFiniteOverRat (d2.k' ⊔ F) := (B.gal.1 d2.k' F).2.2.1 inferInstance fdF
  have hKk : d2.k ⊔ F ≤ d2.k' ⊔ F := sup_le_sup_right (by unfold I2.k'; exact le_sup_left) F
  obtain ⟨hu, hirr⟩ := ArtinGaloisProofs.StepWeightsRepresentation.unr_irr fdK fdkf hcyc.2.1 hKk hcyc.1 hcyc.2.2.2.1 hrep hψ hcos hiso
    d3.b κ d3.hb hκ hstep d3.j
  obtain ⟨φ, e, hcusp, hwt, hatt⟩ := ArtinGaloisProofs.StepWeightsRepresentation.aut_of hR d3.b κ d3.hb hκ (d2.k ⊔ F) d3.ι hrep hu hstep hirr
  obtain ⟨he, hcsdf⟩ := ArtinGaloisProofs.StepWeightsRepresentation.exponent_eq_and_conjSelfDual_of_attached d3.ι hcusp e r hcsd hatt
  have hsat := ArtinGaloisProofs.StepWeightsRepresentation.satAE_of_attached hatt
  have hinf := ArtinGaloisProofs.StepWeightsRepresentation.inf_step d3.ι e he d3.b κ hwt
  let f : RamanujanSelberg.Form ↥(d2.k ⊔ F) := ⟨p, Nat.Prime.pos Fact.out, φ, hcusp⟩
  have hpC : (p : ℂ) = 2 * (d3.b : ℂ) + 1 := by exact_mod_cast d3.hb
  refine ⟨f, rfl, ⟨hsat, fun τ => ⟨_, hinf τ, ?_, ?_⟩, hcsdf⟩, ?_, ?_⟩
  · exact (ArtinGaloisProofs.StepWeightsRepresentation.stepW_nodup d3.b κ hκ).map fun x y h => by exact_mod_cast h
  · intro z hz
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hz
    refine ⟨a - d3.b, ?_⟩
    show (a : ℂ) = ((a - d3.b : ℤ) : ℂ) + ((p : ℂ) - 1) / 2
    rw [hpC]
    push_cast
    ring
  · exact (hSI _ f d3.b κ d3.hb hsat).1 hinf
  · exact ArtinGaloisProofs.StepWeightsRepresentation.belongs_of hR d3.ι f e he r
      (ArtinGaloisProofs.StepWeightsRepresentation.regAlgTw_of_wt d3.ι f e d3.b κ hκ hwt) hsat hrep (ArtinGaloisProofs.StepWeightsRepresentation.semisimple_of_irreducible₁₁ hirr) hatt
