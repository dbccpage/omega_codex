import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TowerConditions
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.LinkedForms
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.Chebotarev.ClassicalStatements
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.LinkedPlaces.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

def GaloisRepExistsUnramified : Prop := ∀ (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (w : ℕ) (ι : PadicAlgCl p ≃+* ℂ)
    (Tw : ArtinGalois.FieldTowers.Tower2 k) (g₁ : 𝔾 p) (e : ℕ) (t : Tw.Dat) (f : RamanujanSelberg.Form k),
  IsGround C k → Good C k w ι Tw g₁ e t f → ∀ h : f.n = C.N, ∃ r : DworkFamily.St.Rep p C.N,
    ArtinGalois.Aut.Belongs ι f (ArtinGalois.BMid.castRepDimension h r) ∧ ∀ v : RamanujanSelberg.Pl k, (p : 𝓞 k) ∉ v.asIdeal → ArtinGalois.Aut.Unr v f.φ

theorem galoisRepExistsUnramified_holds : GaloisRepExistsUnramified (p := p) := by
  intro C k _ _ w ι Tw g₁ e t f _ hG h
  obtain ⟨hGaloisRepExistsAlmostEverywhere, hLG, hLGP, -⟩ := ArtinGaloisProofs.B3low.rec_parts ArtinSoluble.X.d8.ReciprocityC_holds
  obtain ⟨⟨-, -, polarization_condition⟩, -, hsat, -, -⟩ := hG.mem
  obtain ⟨hsph, hreg, -⟩ := polarization_condition
  have hb : f.n = 2 * C.b + 1 := h
  have hra : UnitaryTraceFormula.RegAlgTw f ((f.n : ℤ) - 1) := ArtinGaloisProofs.B3low.regAlgTw_of (b := C.b) hb hreg
  obtain ⟨ρ, hrep, hss, -, hatt⟩ := hGaloisRepExistsAlmostEverywhere p k ι f ((f.n : ℤ) - 1) (Or.inr inferInstance) hra hsph
  have hbel : ArtinGalois.Aut.Belongs ι f ρ := ArtinGaloisProofs.B3low.belongs_of ι hLG hLGP f hsph hra ρ hrep hss hatt
  refine ⟨ArtinGalois.BMid.castRepDimension h.symm ρ, ?_, fun v hv => ?_⟩
  · rwa [ArtinAllFieldsProofs.LinkedPlaces.castRep_castRep_symm]
  · have hvS : v ∉ Tw.S := by
      intro hmem
      have hd : v ∈ Tw.Sd := by
        classical rcases Finset.mem_union.1 hmem with hd | hf
        · exact hd
        · rw [hG.tw.sf] at hf; exact absurd hf (Finset.notMem_empty _)
      rcases (hG.tw.sd v).1 hd with hP | ⟨v', hP, hc⟩
      · exact hv (ArtinAllFieldsProofs.LinkedPlaces.prime_mem_asIdeal_of_plOf hP)
      · exact hv ((ArtinGaloisProofs.B3low.natCast_mem_conj hc p).1 (ArtinAllFieldsProofs.LinkedPlaces.prime_mem_asIdeal_of_plOf hP))
    exact ArtinGaloisProofs.B3low.unr_of_sat hsph f.cusp (hsat ⟨v, hvS⟩)

end ArtinAllFieldsProofs.EligibleFormCount.Count
