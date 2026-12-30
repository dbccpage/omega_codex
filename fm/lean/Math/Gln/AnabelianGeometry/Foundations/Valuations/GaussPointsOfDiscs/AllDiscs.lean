import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPointsOfDiscs.InnerDisc
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPointsOfDiscs.Statement
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

namespace GaussValuationMembership
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem via_inv (k : FinitePadicSubfield l) {f : F} (hf0 : f ≠ 0) {c r : Ω} (hc : c ∈ b.O) (hr : ‖b.j r‖ < 1) (hr0 : r ≠ 0)
    {V : ValuationSubring F} (hV : LiesOverGaussPoint₂ b ((f⁻¹ - algebraMap Ω F c) / algebraMap Ω F r) V) :
    ∃ g ∈ Subfield.closure (insert f (algebraMap Ω F '' {c | b.j c ∈ k.1})),
      (∀ W, LiesOverGaussPoint₂ b f W → LiesOverGaussPoint₂ b g W) ∧ LiesOverGaussPoint₂ b g V := by
  obtain ⟨g, hg, hW, hgV⟩ := caseB k hc hr hr0 hV
  refine ⟨g, ?_, fun W hw => hW W (liesOverGaussPoint_inv₃ hw), hgV⟩
  have hle : Subfield.closure (insert f⁻¹ (algebraMap Ω F '' {c | b.j c ∈ k.1})) ≤
      Subfield.closure (insert f (algebraMap Ω F '' {c | b.j c ∈ k.1})) := by
    rw [Subfield.closure_le]
    rintro z (rfl | hz)
    · exact inv_mem (Subfield.subset_closure (Set.mem_insert _ _))
    · exact Subfield.subset_closure (Set.mem_insert_of_mem _ hz)
  exact hle hg

theorem caseA1 (k : FinitePadicSubfield l) {f : F} (hf0 : f ≠ 0) {c r : Ω} (hcr : ‖b.j c‖ ≤ ‖b.j r‖) (hr1 : 1 < ‖b.j r‖)
    (hr0 : r ≠ 0) {V : ValuationSubring F} (hV : LiesOverGaussPoint₂ b ((f - algebraMap Ω F c) / algebraMap Ω F r) V) :
    ∃ g ∈ Subfield.closure (insert f (algebraMap Ω F '' {c | b.j c ∈ k.1})),
      (∀ W, LiesOverGaussPoint₂ b f W → LiesOverGaussPoint₂ b g W) ∧ LiesOverGaussPoint₂ b g V := by
  have hrn : 0 < ‖b.j r‖ := norm_pos_iff.2 ((_root_.map_ne_zero _).2 hr0)
  have hcO : c / r ∈ b.O := by
    rw [← norm_le_one_iff, map_div₀, norm_div]; exact (div_le_one hrn).2 hcr
  have hR : algebraMap Ω F r ≠ 0 := (_root_.map_ne_zero _).2 hr0
  have h1 := liesOverGaussPoint_inv₃ (shift hV hcO)
  have hri : ‖b.j r⁻¹‖ < 1 := by rw [map_inv₀, norm_inv]; exact inv_lt_one_of_one_lt₀ hr1
  refine via_inv k hf0 b.O.zero_mem hri (inv_ne_zero hr0) ?_
  have e : ((f - algebraMap Ω F c) / algebraMap Ω F r + algebraMap Ω F (c / r))⁻¹ =
      (f⁻¹ - algebraMap Ω F 0) / algebraMap Ω F r⁻¹ := by
    have h2 : (f - algebraMap Ω F c) / algebraMap Ω F r + algebraMap Ω F (c / r) = f / algebraMap Ω F r := by
      rw [map_div₀]; field_simp; ring
    rw [h2, map_zero, sub_zero, map_inv₀]
    field_simp
  rwa [e] at h1

theorem caseA2 (k : FinitePadicSubfield l) {f : F} (hf0 : f ≠ 0) {c r : Ω} (hrc : ‖b.j r‖ < ‖b.j c‖) (hc1 : 1 < ‖b.j c‖)
    (hr0 : r ≠ 0) {V : ValuationSubring F} (hV : LiesOverGaussPoint₂ b ((f - algebraMap Ω F c) / algebraMap Ω F r) V) :
    ∃ g ∈ Subfield.closure (insert f (algebraMap Ω F '' {c | b.j c ∈ k.1})),
      (∀ W, LiesOverGaussPoint₂ b f W → LiesOverGaussPoint₂ b g W) ∧ LiesOverGaussPoint₂ b g V := by
  have hc0 : c ≠ 0 := by intro h0; rw [h0, map_zero, norm_zero] at hc1; linarith
  have hcn : 0 < ‖b.j c‖ := norm_pos_iff.2 ((_root_.map_ne_zero _).2 hc0)
  have hC : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have hR : algebraMap Ω F r ≠ 0 := (_root_.map_ne_zero _).2 hr0
  have hci : c⁻¹ ∈ b.O := by
    rw [← norm_le_one_iff, map_inv₀, norm_inv]; exact (inv_lt_one_of_one_lt₀ hc1).le
  have hrc' : ‖b.j (r / c)‖ < 1 := by rw [map_div₀, norm_div]; exact (div_lt_one hcn).2 hrc
  have hr' : ‖b.j (-r / c ^ 2)‖ < 1 := by
    rw [map_div₀, norm_div, map_neg, norm_neg, map_pow, norm_pow]
    have : ‖b.j c‖ < ‖b.j c‖ ^ 2 := by nlinarith
    exact (div_lt_one (by positivity)).2 (hrc.trans this)
  have hr0' : -r / c ^ 2 ≠ 0 := div_ne_zero (neg_ne_zero.2 hr0) (pow_ne_zero _ hc0)
  refine via_inv k hf0 hci hr' hr0' ?_
  obtain ⟨y, hy⟩ : ∃ y, y = (f - algebraMap Ω F c) / algebraMap Ω F r := ⟨_, rfl⟩
  rw [← hy] at hV
  have hf : f = algebraMap Ω F c * (1 + algebraMap Ω F (r / c) * y) := by
    rw [hy, map_div₀]; field_simp; ring
  have hsm : V.valuation (algebraMap Ω F (r / c) * y) < 1 := by
    rw [map_mul, val1 hV, mul_one]; exact small_of_norm hV.1 hrc'
  have hw1 : V.valuation (1 + algebraMap Ω F (r / c) * y) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hsm), map_one]
  have hw0 : (1 + algebraMap Ω F (r / c) * y) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hw1; exact zero_ne_one hw1
  refine pert hV ?_
  have hf' : f = algebraMap Ω F c + algebraMap Ω F r * y := by rw [hy]; field_simp; ring
  have hcry : algebraMap Ω F c + algebraMap Ω F r * y ≠ 0 := hf' ▸ hf0
  have hw0' : 1 + algebraMap Ω F r / algebraMap Ω F c * y ≠ 0 := by rwa [map_div₀] at hw0
  have e : (f⁻¹ - algebraMap Ω F c⁻¹) / algebraMap Ω F (-r / c ^ 2) - y =
      -(algebraMap Ω F (r / c) * y * y) * (1 + algebraMap Ω F (r / c) * y)⁻¹ := by
    rw [hf', map_div₀, map_div₀, map_inv₀, map_neg, map_pow]
    field_simp
    ring
  rw [e, map_mul, Valuation.map_neg, map_inv₀, hw1, inv_one, mul_one, map_mul, map_mul, val1 hV, mul_one, mul_one]
  exact small_of_norm hV.1 hrc'

end GaussValuationMembership

theorem existsFunctionAddingDisc_holds : ExistsFunctionAddingDisc := by
  intro l _ Ω κ F _ _ _ _ b k f c r V hF hf hr0 hV
  have hf0 : f ≠ 0 := by rintro rfl; exact hf isAlgebraic_zero
  by_cases hc : c ∈ b.O
  · by_cases hr1 : ‖b.j r‖ < 1
    · exact GaussValuationMembership.caseB k hc hr1 hr0 hV
    · by_cases hr2 : ‖b.j r‖ = 1
      · refine ⟨f, Subfield.subset_closure (Set.mem_insert _ _), fun W hW => hW, ?_⟩
        have hrO : r ∈ b.O := GaussValuationMembership.norm_le_one_iff.1 hr2.le
        have hri : r⁻¹ ∈ b.O := GaussValuationMembership.norm_le_one_iff.1 (by rw [map_inv₀, norm_inv, hr2, inv_one])
        have h1 := GaussValuationMembership.shift (GaussValuationMembership.gaussValuation_unit_mul hV hr0 hrO hri) hc
        have hR : algebraMap Ω F r ≠ 0 := (_root_.map_ne_zero _).2 hr0
        have e : algebraMap Ω F r * ((f - algebraMap Ω F c) / algebraMap Ω F r) + algebraMap Ω F c = f := by
          field_simp; ring
        rwa [e] at h1
      · have hr3 : 1 < ‖b.j r‖ := lt_of_le_of_ne (not_lt.1 hr1) (Ne.symm hr2)
        exact GaussValuationMembership.caseA1 k hf0 ((GaussValuationMembership.norm_le_one_iff.2 hc).trans hr3.le) hr3 hr0 hV
  · have hc1 : 1 < ‖b.j c‖ := lt_of_not_ge fun hle => hc (GaussValuationMembership.norm_le_one_iff.1 hle)
    by_cases h : ‖b.j r‖ < ‖b.j c‖
    · exact GaussValuationMembership.caseA2 k hf0 h hc1 hr0 hV
    · exact GaussValuationMembership.caseA1 k hf0 (not_lt.1 h) (lt_of_lt_of_le hc1 (not_lt.1 h)) hr0 hV

end PadicSections.G.LocalCurveModels
