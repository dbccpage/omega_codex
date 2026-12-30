import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingTower.PlaceRepresentatives
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.AxisData
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.WeightStep
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftExistence.FiniteProjectiveImage
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift

noncomputable section
namespace ArtinGaloisProofs.B3pre1

section data
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

omit [Fact p.Prime] in
theorem cmField_le_quadraticExtension_of_le {F : Fld} (h : d2.kp ≤ F) : d2.k ≤ kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) F := by
  have hF : F ≤ kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) F := le_sup_left
  have hkp := h.trans hF
  have ha : ArtinGalois.Data.sq (-(d2.q1 : ℚ)) ∈ kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) F :=
    (le_sup_right : _ ≤ kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) F) (IntermediateField.mem_adjoin_simple_self ℚ _)
  have hb : ArtinGalois.Data.sq ((d2.q1 : ℚ) * d2.q2) ∈ kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) F :=
    hkp ((le_sup_left : sqrtF _ ≤ d2.kp) (sq_mem _))
  have hl : ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2) ∈ kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) F :=
    hkp ((le_sup_right : sqrtF _ ≤ d2.kp) (sq_mem _))
  have hq : (d2.q1 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d2.prime.1.ne_zero
  have hc : ArtinGalois.Data.sq (-(d2.q2 : ℚ)) ∈ kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) F := by
    refine mem_of_sq hq ha hb ?_
    rw [mul_pow, mul_pow, sq_spec, sq_spec, sq_spec]
    simp only [map_neg, map_mul, map_natCast]
    ring
  show d2.E ⊔ sqrtF (-(d2.q2 : ℚ)) ⊔ sqrtF ((d2.l1 : ℚ) * d2.l2) ≤ _
  exact sup_le (sup_le (IntermediateField.adjoin_simple_le_iff.2 ha) (IntermediateField.adjoin_simple_le_iff.2 hc))
    (IntermediateField.adjoin_simple_le_iff.2 hl)

omit [Fact p.Prime] in
theorem realSubfield_le_cmField : d2.kp ≤ d2.k := by
  have ha : ArtinGalois.Data.sq (-(d2.q1 : ℚ)) ∈ d2.k := (le_sup_left.trans le_sup_left : d2.E ≤ d2.k) (sq_mem _)
  have hb : ArtinGalois.Data.sq (-(d2.q2 : ℚ)) ∈ d2.k :=
    (le_sup_right.trans le_sup_left : sqrtF (-(d2.q2 : ℚ)) ≤ d2.k) (sq_mem _)
  have hl : ArtinGalois.Data.sq ((d2.l1 : ℚ) * d2.l2) ∈ d2.k := (le_sup_right : sqrtF _ ≤ d2.k) (sq_mem _)
  have hc : ArtinGalois.Data.sq ((d2.q1 : ℚ) * d2.q2) ∈ d2.k := by
    refine mem_of_sq (q := 1) one_ne_zero ha hb ?_
    rw [mul_pow, mul_pow, sq_spec, sq_spec, sq_spec]
    simp only [map_neg, map_mul, map_natCast, map_one]
    ring
  exact sup_le (IntermediateField.adjoin_simple_le_iff.2 hc) (IntermediateField.adjoin_simple_le_iff.2 hl)

omit [Fact p.Prime] in
theorem gal_quadraticExtension_realSubfield : Gal (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d2.kp) = Gal d2.k := by
  refine le_antisymm (CharactersWithLocalConditions.Gal_anti (cmField_le_quadraticExtension_of_le le_rfl)) (CharactersWithLocalConditions.Gal_anti (sup_le realSubfield_le_cmField ?_))
  exact IntermediateField.adjoin_simple_le_iff.2 ((le_sup_left.trans le_sup_left : d2.E ≤ d2.k) (sq_mem _))

theorem ok_sq_kp (d6 : I6 d5) : Ok (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (ArtinGalois.Data.sq (d2.l1 : ℚ)) d2.kp := by
  refine ⟨ArtinGaloisProofs.ImageUnderFieldExtension.totallyReal_of_totReal inferInstance fun c hc x hx =>
      CharactersWithLocalConditions.mem_Gal.1 (ArtinGaloisProofs.InducedHodgeTateWeightStep.complexConjugation_mem_gal_plusField (d2 := d2) hc) x hx,
    ⟨d2.q1, Nat.cast_pos.2 d2.prime.1.pos, by rw [sq_spec]; simp⟩,
    ⟨d2.l1, Nat.cast_pos.2 d2.prime.2.2.1.pos, by rw [sq_spec]; simp⟩, fun hs => ?_⟩
  obtain ⟨σ, hσ, -, hω⟩ := d6.onto 0 (-1) (Or.inr rfl)
  have e : σ (ArtinGalois.Data.sq (d2.l1 : ℚ)) = ArtinGalois.Data.sq (d2.l1 : ℚ) := CharactersWithLocalConditions.mem_Gal.1 hσ _ hs
  unfold I2.ω quad at hω
  rw [if_pos e] at hω
  norm_num at hω

variable (d9 : I9 d8)

theorem frakK_le_compositum : d7.kk ≤ kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F := by
  refine sup_le (cmField_le_quadraticExtension d9) ?_
  have h0 : d9.t 0 = d7.frakKPlus ⊔ d1.Q' := d9.tower.1
  have : d7.frakKPlus ≤ d9.t 0 := by rw [h0]; exact le_sup_left
  exact (this.trans (t0_le_F d9)).trans le_sup_left

theorem data_facts (hC : ArtinGalois.AutomorphyLiftingGlobalData.Claims2) (hD : DataExist) :
    d9.Claims ∧ CExists d9 ∧ AxisExist d9 ∧ d8.Claims ∧ Nonempty (AuxiliaryFieldDatum d9) ∧ ∀ d10 : AuxiliaryFieldDatum d9, ArtinGalois.AutomorphyLiftingGlobalData.PropB2_4ab d9 d10 := by
  obtain ⟨-, -, -, -, hA⟩ := hC
  obtain ⟨-, -, -, h8, -, h9⟩ := hA p d1 d2 d3 d4 d5 d6 d7 d8
  obtain ⟨h9c, hax, hB⟩ := h9 d9
  obtain ⟨d10⟩ := (((((hD.2.2 p d1 d2 d3 d4 d5).2 d6).2 d7).2 d8).2 d9).1
  exact ⟨h9c, (hB d10).2, hax, h8, ⟨d10⟩, fun d10 => (hB d10).1⟩

include d9 in
theorem cc_exists (hC : ArtinGalois.AutomorphyLiftingGlobalData.Claims2) (hD : DataExist) : ∃ c', RegularReciprocity.St.IsComplexConjugationElement c' := by
  obtain ⟨-, ⟨c, hc⟩, -⟩ := data_facts d9 hC hD
  obtain ⟨c', hc', -⟩ := hc.2.2.1
  exact ⟨c', hc'⟩

theorem seed_inputs (hC : ArtinGalois.AutomorphyLiftingGlobalData.Claims2) (hD : DataExist) :
    IsRep (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F) d8.r0 ∧
    AutomorphyLiftingStatement.Irr (Gal (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F)) d8.r0 ∧
    IsConjugateSelfDual₄ (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F d8.r0 ∧
    RedBar (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) (ArtinGalois.Data.sq (d2.l1 : ℚ)) d9.F d8.r0 := by
  obtain ⟨-, ⟨c, hc⟩, hax, h8, ⟨d10⟩, hB⟩ := data_facts d9 hC hD
  have hKF : Gal (kF (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) d9.F) ≤ Gal d7.kk := CharactersWithLocalConditions.Gal_anti (frakK_le_compositum d9)
  have hrep : IsRep d7.kk d8.r0 :=
    ArtinGaloisProofs.InducedHodgeTateWeightStep.isRep_indRep (ArtinGaloisProofs.InducedHodgeTateWeightStep.finiteDimensional_compositum d7) d8.hψ.1 d8.cos
  obtain ⟨c', hc', -⟩ := hc.2.2.1
  obtain ⟨hc'F, hc'δ, hcc⟩ := ArtinGaloisProofs.PolarizedExtensionReduction.cc_facts d9 hc'
  refine ⟨isRep_mono hrep hKF, ?_, conjugateSelfDual_restrict hrep h8.1 hKF hc' hc'F hc'δ hcc ⟨_, sq_spec _⟩,
    redBar_of h8.2.2.2.1 hKF⟩
  obtain ⟨⟨dW, a, hW⟩, tt, htt⟩ := hax c hc d8.Pv (ArtinGaloisProofs.PolarizedExtensionReduction.smallV d8)
  have habs := (hB d10 c hc d8.Pv (ArtinGaloisProofs.PolarizedExtensionReduction.smallV d8) dW a hW tt htt).1.1
  refine irr_mono (irr_of_absIrr habs) (CharactersWithLocalConditions.Gal_anti ?_)
  exact (sup_le (ArtinGaloisProofs.PolarizedExtensionReduction.F_le_K d9)
    (IntermediateField.adjoin_simple_le_iff.2 (ArtinGaloisProofs.PolarizedExtensionReduction.δ_mem_K d9))).trans le_sup_left

end data
end ArtinGaloisProofs.B3pre1
