import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingTower.PlaceRepresentatives
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.WeightStep
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InitialLift.CoefficientRing
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftExistence.LiftsFromSpan
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftExistence.DiagonalCharacters
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift LocalLiftingRing

noncomputable section
namespace ArtinGaloisProofs.B3pre1

section data
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7} (d9 : I9 d8)

theorem seedSpan_of (Sd : PropB4_2seed) (h9 : d9.Claims) (hdist : SeedDist d9) (E : Cf p) (ρ : AutomorphyLiftingStatement.Rep p (OE E))
    (fdE : FiniteDimensional ℚ_[p] E) (hl : IsLift (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (ArtinGalois.Data.sq (d2.l1 : ℚ)) d9.F ρ)
    (hi : AutomorphyLiftingStatement.Iso (Gal (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F)) d8.r0 (push (toPadicAlgClosure E) ρ)) :
    SpansE (Gal (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F)) ρ := by
  obtain ⟨Z, hZ⟩ := hi
  let e : ZMod p ≃ Fin p := (Equiv.ofBijective _ (idx_bij (d6 := d6) (d8 := d8))).symm
  have he : ∀ a, d6.c (d8.s (e a)) = a := fun a => (Equiv.ofBijective _ (idx_bij (d6 := d6) (d8 := d8))).apply_symm_apply a
  have hX : ∀ g ∈ Gal (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F), Z⁻¹ * push (toPadicAlgClosure E) ρ g * Z⁻¹⁻¹ = d8.r0 g :=
    fun g hg => by rw [hZ g hg]; group
  refine Sd p _ _ d9.F E ρ Z⁻¹ e d6.c (H0 d9) (fun a g => vertexCharacter d8 (e a) g) d3.ge7 (admissible_largeField d9 h9) fdE hl (H0_le d9)
    ?_ (seed_onto d9 h9) ?_ ?_ ?_
  · intro g hg a a' hne
    rw [hX g hg]
    apply seed_mono d9 hg
    rw [he, he]
    rwa [chi_sq] at hne
  · intro g hg
    rw [hX g (H0_le d9 hg), seed_diag d9 hg]
    congr 1
    funext i
    simp only [Equiv.apply_symm_apply]
  · intro a ha
    exact hdist.1 (e a) (e (-a)) (by rw [he, he]) (by rw [he]; exact ha)
  · intro a ha a' ha' hne
    exact hdist.2 (e a) (e (-a)) (e a') (e (-a')) (by rw [he, he]) (by rw [he, he]) (by rw [he]; exact ha)
      (by rw [he]; exact ha') (by rw [he, he]; exact hne)

end data

end ArtinGaloisProofs.B3pre1
