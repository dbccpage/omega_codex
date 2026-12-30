import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingTower.PlaceRepresentatives
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.WeightStep
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InitialLift.CoefficientRing
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftExistence.TowerInclusions
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift LocalLiftingRing

noncomputable section
namespace ArtinGaloisProofs.B3pre1

section data
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7} (d9 : I9 d8)

theorem projs_F (PF : ProjFacts) (hC : ArtinGalois.AutomorphyLiftingGlobalData.Claims2) (hD : DataExist) {E : Cf p} (fdE : FiniteDimensional ℚ_[p] E)
    {ρ : AutomorphyLiftingStatement.Rep p (OE E)} (hl : IsLift (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (ArtinGalois.Data.sq (d2.l1 : ℚ)) d2.kp ρ) :
    InvolutionProjectors (Gal (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F)) ρ = InvolutionProjectors (Gal (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d2.kp)) ρ := by
  obtain ⟨h9c, -⟩ := data_facts d9 hC hD
  have h7 := d3.ge7
  have okF : ∀ {B : Fld}, B ≤ d9.F → Ok (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (ArtinGalois.Data.sq (d2.l1 : ℚ)) B :=
    fun hB => admissible_of_le d9 h9c hB
  have h0 : d9.t 0 = d7.s2 ⊔ d7.s3 ⊔ d1.Q' := d9.tower.1
  have hkp2 : d2.kp ≤ d7.s2 := d7.st2.1.1
  have hkp3 : d2.kp ≤ d7.s3 := d7.st3.1.1
  have h2t : d7.s2 ≤ d9.t 0 := by rw [h0]; exact le_sup_left.trans le_sup_left
  have h3t : d7.s3 ≤ d9.t 0 := by rw [h0]; exact le_sup_right.trans le_sup_left
  have hQt : d1.Q' ≤ d9.t 0 := by rw [h0]; exact le_sup_right
  have hkpt : d2.kp ≤ d9.t 0 := hkp2.trans h2t
  have htF := t0_le_F d9
  have e3 : d2.kp ⊔ d1.Q' ⊔ d7.s2 ⊔ d7.s3 = d9.t 0 := by
    refine le_antisymm (sup_le (sup_le (sup_le hkpt hQt) h2t) h3t) ?_
    rw [h0]
    exact sup_le (sup_le (le_sup_right.trans le_sup_left) le_sup_right) (le_sup_right.trans (le_sup_left.trans le_sup_left))
  have hB1 : d2.kp ⊔ d1.Q' ≤ d9.F := (sup_le hkpt hQt).trans htF
  have hB2 : d2.kp ⊔ d1.Q' ⊔ d7.s2 ≤ d9.F := (sup_le (sup_le hkpt hQt) h2t).trans htF
  have hNst : ∀ g ∈ Gal d2.kp, ∀ x ∈ IntermediateField.normalClosure ℚ d1.Q' Qb,
      g x ∈ IntermediateField.normalClosure ℚ d1.Q' Qb := fun g _ x hx =>
    (IntermediateField.normal_iff_forall_map_le'.1 inferInstance g) ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩)
  have p1 := projs_step PF h7 fdE (ok_sq_kp d6) hl (le_sup_left : d2.kp ≤ d2.kp ⊔ d1.Q')
    (sup_le_sup_left (IntermediateField.le_normalClosure d1.Q') _) (galOver_sup le_rfl hNst) (admissible_realSubfield_sup_normalClosure d9 hC hD)
  have p2 := projs_step PF h7 fdE (okF hB1) (isLift_mono hl le_sup_left)
    (le_sup_left : d2.kp ⊔ d1.Q' ≤ d2.kp ⊔ d1.Q' ⊔ d7.s2) le_rfl
    (galOver_sup (base := d2.kp) le_sup_left d7.st2.1.2.2.2.2.2.1) (okF hB2)
  have p3 := projs_step PF h7 fdE (okF hB2) (isLift_mono hl (le_sup_left.trans le_sup_left))
    (le_sup_left : d2.kp ⊔ d1.Q' ⊔ d7.s2 ≤ d2.kp ⊔ d1.Q' ⊔ d7.s2 ⊔ d7.s3) le_rfl
    (galOver_sup (base := d2.kp) (le_sup_left.trans le_sup_left) d7.st3.1.2.2.2.2.2.1) (okF (e3 ▸ htF))
  have pt : ∀ i ≤ d9.m, InvolutionProjectors (Gal (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (d9.t i))) ρ =
      InvolutionProjectors (Gal (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (d9.t 0))) ρ := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have hs := d9.tower.2 i hi
      rw [← ih (Nat.le_of_succ_le hi)]
      exact projs_step PF h7 fdE (okF (t_le_F d9 i (Nat.le_of_succ_le hi)))
        (isLift_mono hl (hkpt.trans (t0_le_t d9 i (Nat.le_of_succ_le hi)))) hs.1.1 le_rfl
        (galOver_of_stable hs.1.1 hs.1.2.2.2.2.2.1) (okF (t_le_F d9 (i + 1) hi))
  rw [show d9.F = d9.t d9.m from rfl, pt _ le_rfl, ← e3, p3, p2, p1]

end data
end ArtinGaloisProofs.B3pre1
