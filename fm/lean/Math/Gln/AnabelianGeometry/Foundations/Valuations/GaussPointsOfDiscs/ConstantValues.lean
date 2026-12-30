import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.ScalingToUnit
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

namespace GaussValuationMembership
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem val1 {y : F} {V : ValuationSubring F} (h : LiesOverGaussPoint₂ b y V) : V.valuation y = 1 := by
  simpa using h.2 0 b.O.zero_mem

theorem mem_of {y : F} {V : ValuationSubring F} (h : LiesOverGaussPoint₂ b y V) : y ∈ V :=
  (V.valuation_le_one_iff _).1 (val1 h).le

theorem pert {y z : F} {V : ValuationSubring F} (h : LiesOverGaussPoint₂ b y V) (hz : V.valuation (z - y) < 1) : LiesOverGaussPoint₂ b z V := by
  refine ⟨h.1, fun c hc => ?_⟩
  have e : z - algebraMap Ω F c = (y - algebraMap Ω F c) + (z - y) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h.2 c hc]; exact hz), h.2 c hc]

theorem shift {y : F} {V : ValuationSubring F} (h : LiesOverGaussPoint₂ b y V) {d : Ω} (hd : d ∈ b.O) :
    LiesOverGaussPoint₂ b (y + algebraMap Ω F d) V := by
  refine ⟨h.1, fun c hc => ?_⟩
  have e : y + algebraMap Ω F d - algebraMap Ω F c = y - algebraMap Ω F (c - d) := by rw [map_sub]; ring
  rw [e]; exact h.2 _ (b.O.sub_mem hc hd)

theorem vunit {V : ValuationSubring F} (h1 : ∀ c, algebraMap Ω F c ∈ V ↔ c ∈ b.O) {ν : Ω} (hν : ν ≠ 0)
    (ha : ν ∈ b.O) (hb : ν⁻¹ ∈ b.O) : V.valuation (algebraMap Ω F ν) = 1 := by
  have e1 : V.valuation (algebraMap Ω F ν) ≤ 1 := (V.valuation_le_one_iff _).2 ((h1 ν).2 ha)
  have e2 : V.valuation (algebraMap Ω F ν⁻¹) ≤ 1 := (V.valuation_le_one_iff _).2 ((h1 _).2 hb)
  have e3 : V.valuation (algebraMap Ω F ν) * V.valuation (algebraMap Ω F ν⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hν, map_one, map_one]
  by_contra hne
  have h4 := lt_of_le_of_lt (mul_le_of_le_one_right' e2) (lt_of_le_of_ne e1 hne)
  exact absurd e3 (ne_of_lt h4)

theorem gaussValuation_unit_mul {y : F} {V : ValuationSubring F} (h : LiesOverGaussPoint₂ b y V) {ν : Ω} (hν : ν ≠ 0) (ha : ν ∈ b.O)
    (hb : ν⁻¹ ∈ b.O) : LiesOverGaussPoint₂ b (algebraMap Ω F ν * y) V := by
  refine ⟨h.1, fun c hc => ?_⟩
  have e : algebraMap Ω F ν * y - algebraMap Ω F c = algebraMap Ω F ν * (y - algebraMap Ω F (ν⁻¹ * c)) := by
    rw [map_mul, mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hν, map_one, one_mul]
  rw [e, map_mul, h.2 _ (mul_mem hb hc), mul_one]
  exact vunit h.1 hν ha hb

theorem norm_le_one_iff {c : Ω} : ‖b.j c‖ ≤ 1 ↔ c ∈ b.O := (b.ok.2.2.1 c).symm

theorem veq {V : ValuationSubring F} (h1 : ∀ c, algebraMap Ω F c ∈ V ↔ c ∈ b.O) {x x' : Ω} (hx' : x' ≠ 0)
    (he : ‖b.j x‖ = ‖b.j x'‖) : V.valuation (algebraMap Ω F x) = V.valuation (algebraMap Ω F x') := by
  have hj : b.j x' ≠ 0 := (_root_.map_ne_zero _).2 hx'
  have hn : ‖b.j x'‖ ≠ 0 := norm_ne_zero_iff.2 hj
  have hx : x ≠ 0 := by
    rintro rfl; rw [map_zero, norm_zero] at he; exact hn he.symm
  have hq : ‖b.j (x / x')‖ = 1 := by rw [map_div₀, norm_div, he, div_self hn]
  have hq' : ‖b.j (x / x')⁻¹‖ = 1 := by rw [map_inv₀, norm_inv, hq, inv_one]
  have hu := vunit h1 (div_ne_zero hx hx') (norm_le_one_iff.1 hq.le) (norm_le_one_iff.1 hq'.le)
  have e : x = (x / x') * x' := by field_simp
  rw [e, map_mul, map_mul, hu, one_mul]

theorem vlt {V : ValuationSubring F} (h1 : ∀ c, algebraMap Ω F c ∈ V ↔ c ∈ b.O) {x x' : Ω} (hx' : x' ≠ 0)
    (hl : ‖b.j x‖ < ‖b.j x'‖) : V.valuation (algebraMap Ω F x) < V.valuation (algebraMap Ω F x') := by
  have hj : b.j x' ≠ 0 := (_root_.map_ne_zero _).2 hx'
  have hn : 0 < ‖b.j x'‖ := norm_pos_iff.2 hj
  have hq : ‖b.j (x / x')‖ < 1 := by rw [map_div₀, norm_div, div_lt_one hn]; exact hl
  have hle : V.valuation (algebraMap Ω F (x / x')) ≤ 1 :=
    (V.valuation_le_one_iff _).2 ((h1 _).2 (norm_le_one_iff.1 hq.le))
  have hlt : V.valuation (algebraMap Ω F (x / x')) < 1 := by
    refine lt_of_le_of_ne hle fun heq => ?_
    by_cases hq0 : x / x' = 0
    · rw [hq0, map_zero, map_zero] at heq; exact zero_ne_one heq
    · have h2 : V.valuation (algebraMap Ω F (x / x')⁻¹) = 1 := by rw [map_inv₀, map_inv₀, heq, inv_one]
      have h3 : (x / x')⁻¹ ∈ b.O := (h1 _).1 ((V.valuation_le_one_iff _).1 h2.le)
      have h4 := norm_le_one_iff.2 h3
      rw [map_inv₀, norm_inv] at h4
      have h5 : 0 < ‖b.j (x / x')‖ := norm_pos_iff.2 ((_root_.map_ne_zero _).2 hq0)
      have := (inv_le_one₀ h5).1 h4
      linarith
  have hv0 : 0 < V.valuation (algebraMap Ω F x') := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hx')
  have e : x = (x / x') * x' := by field_simp
  rw [e, map_mul, map_mul]
  exact mul_lt_of_lt_one_left hv0 hlt

end GaussValuationMembership
end PadicSections.G.LocalCurveModels
