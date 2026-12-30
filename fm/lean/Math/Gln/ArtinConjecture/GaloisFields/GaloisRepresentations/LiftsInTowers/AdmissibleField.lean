import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftsInTowers.CoefficientExtension
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingTower.PlaceRepresentatives
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData
noncomputable section
namespace ArtinGaloisProofs.B3pre2
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

theorem sq_sq (a : ℚ) : ArtinGalois.Data.sq a ^ 2 = algebraMap ℚ Qb a :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb a) two_pos)

theorem mem_gal {k : Fld} {g : AbsGaloisRat} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x := by
  unfold Gal; exact IntermediateField.mem_fixingSubgroup_iff k g

theorem admissible_largeField_of_involution (d9 : I9 d8) (h6 : d6.Claims) (hc : d9.Claims) :
    Ok (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (ArtinGalois.Data.sq (d2.l1 : ℚ)) d9.F := by
  obtain ⟨hr, hfd⟩ := ArtinGaloisProofs.PolarizedExtensionReduction.F_facts d9
  refine ⟨ArtinGaloisProofs.ImageUnderFieldExtension.totallyReal_of_totReal hfd hr, ⟨(d2.q1 : ℚ), by exact_mod_cast d2.prime.1.pos, ?_⟩,
    ⟨(d2.l1 : ℚ), by exact_mod_cast d2.prime.2.2.1.pos, ?_⟩, ?_⟩
  · rw [sq_sq]; simp
  · rw [sq_sq]; simp
  · intro hs
    obtain ⟨σ4, hσ4, -, hω⟩ := d6.onto 0 (-1) (Or.inr rfl)
    have hsM : ArtinGalois.Data.sq (d2.l1 : ℚ) ∈ d6.Mt :=
      h6.1.1.1 (le_sup_right (a := d2.kp) (IntermediateField.mem_adjoin_simple_self ℚ _))
    obtain ⟨g, hg, -, -, -, hgM⟩ := hc.2.1 1 (one_mem _) 1 1 (one_mem _) σ4 hσ4
    have h1 : g (ArtinGalois.Data.sq (d2.l1 : ℚ)) = ArtinGalois.Data.sq (d2.l1 : ℚ) := mem_gal.1 hg _ hs
    rw [hgM _ hsM] at h1
    have : d2.ω σ4 = 1 := by simp [I2.ω, quad, h1]
    rw [this] at hω; norm_num at hω

end ArtinGaloisProofs.B3pre2
