import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingTower.PlaceRepresentatives
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.WeightStep
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InitialLift.CoefficientRing
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftExistence.ProjectorsOverTower
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift LocalLiftingRing

noncomputable section
namespace ArtinGaloisProofs.B3pre1

section data
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7} (d9 : I9 d8)

theorem lifts_of (hC : ArtinGalois.AutomorphyLiftingGlobalData.Claims2) (hD : DataExist) (hP : ArtinGalois.AutomorphyLiftingGlobalData.PiLoc) (B41 : LemmaB4_1) (PF : ProjFacts)
    (Fm : PropB4_2form)
    (seedSpan : ∀ (E : Cf p) (ρ : AutomorphyLiftingStatement.Rep p (OE E)), FiniteDimensional ℚ_[p] E →
      IsLift (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (ArtinGalois.Data.sq (d2.l1 : ℚ)) d9.F ρ →
      AutomorphyLiftingStatement.Iso (Gal (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F)) d8.r0 (push (toPadicAlgClosure E) ρ) →
      SpansE (Gal (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F)) ρ) :
    ∃ E r₀ r₁, ArtinGalois.AutomorphyLiftingGlobalData.Lifts d9 E r₀ r₁ := by
  obtain ⟨h9c, -⟩ := data_facts d9 hC hD
  obtain ⟨sr, si, sc, sb⟩ := seed_inputs d9 hC hD
  obtain ⟨E₀, fd₀, H₀⟩ := B41 p _ _ d9.F d8.r0 d3.ge7 (admissible_largeField d9 h9c) sr si sc sb
  have h : p = d4.f.n := by
    have e1 : d4.f.n = 2 * d3.b + 1 := by letI := d4.cm; exact d4.linked.rank
    have e2 := d3.hb
    omega
  obtain ⟨pr, pi, pc, pb, D, hDk', hDk, hDiscreteSeriesFourierCoeff, S, hS⟩ := pi_inputs d9 hC hD hP h
  obtain ⟨E₁, fd₁, H₁⟩ := B41 p _ _ d2.kp (ArtinGalois.BMid.castRepDimension h d4.r) d3.ge7 (ok_sq_kp d6) pr pi pc pb
  have fdE : FiniteDimensional ℚ_[p] (E₀ ⊔ E₁ : Cf p) := inferInstance
  obtain ⟨ρ₀, hl₀, hi₀⟩ := H₀ (E₀ ⊔ E₁) le_sup_left fdE
  obtain ⟨ρ₁, hl₁, hi₁⟩ := H₁ (E₀ ⊔ E₁) le_sup_right fdE
  have sp₁ := Fm p _ _ d2.kp (E₀ ⊔ E₁) ρ₁ D d3.ge7 (ok_sq_kp d6) fdE hl₁ hDk'
    (irr_of_iso (iso_mono hi₁ hDk) hDiscreteSeriesFourierCoeff) (finite_mod_scalars (iso_mono hi₁ hDk) S hS)
  have hge : Gal (d2.k ⊔ d9.F) ≤ Gal (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d2.kp) := by
    rw [gal_quadraticExtension_realSubfield]; exact CharactersWithLocalConditions.Gal_anti le_sup_left
  refine ⟨E₀ ⊔ E₁, ρ₀, ρ₁, ⟨fdE, hl₀, isLift_mono hl₁ (realSubfield_le_admissibleField d9), ?_, ⟨h, iso_mono hi₁ hge⟩, ?_, ?_⟩⟩
  · rw [gal_eq d9]; exact hi₀
  · rw [gal_eq d9]; exact seedSpan _ ρ₀ fdE hl₀ hi₀
  · rw [gal_eq d9]
    unfold SpansE
    rw [projs_F d9 PF hC hD fdE hl₁]
    exact sp₁

end data
end ArtinGaloisProofs.B3pre1
