import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ApproximateAddition.Evaluation
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDescent.PointDescent
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

namespace ChartUniformizer
section V
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem vc1 (Q : HPlace K L) {c : K} (hc : c ≠ 0) : Q.1.valuation (algebraMap K L c) = 1 := by
  have h1 : Q.1.valuation (algebraMap K L c) ≤ 1 := (Q.1.valuation_le_one_iff _).2 (Q.2.1 c)
  have h2 : Q.1.valuation (algebraMap K L c⁻¹) ≤ 1 := (Q.1.valuation_le_one_iff _).2 (Q.2.1 _)
  have h3 : Q.1.valuation (algebraMap K L c) * Q.1.valuation (algebraMap K L c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  by_contra hne
  have h4 := lt_of_le_of_lt (mul_le_of_le_one_right' h2) (lt_of_le_of_ne h1 hne)
  exact absurd h3 (ne_of_lt h4)

theorem vx1 {Q : HPlace K L} {x : L} {c : K} (h : ArtinSchreierPicard.Val Q x c) (hc : c ≠ 0) : Q.1.valuation x = 1 := by
  have e := vc1 Q hc
  rw [← e]
  exact Valuation.map_eq_of_sub_lt _ (by rw [e]; exact h)

theorem val_inv {Q : HPlace K L} {x : L} {c : K} (h : ArtinSchreierPicard.Val Q x c) (hc : c ≠ 0) : ArtinSchreierPicard.Val Q x⁻¹ c⁻¹ := by
  have hx := vx1 h hc
  have hx0 : x ≠ 0 := by intro h0; rw [h0, map_zero] at hx; exact zero_ne_one hx
  have hc0 : algebraMap K L c ≠ 0 := (map_ne_zero _).2 hc
  show Q.1.valuation _ < 1
  have e : x⁻¹ - algebraMap K L c⁻¹ = -(x - algebraMap K L c) * x⁻¹ * (algebraMap K L c)⁻¹ := by
    rw [map_inv₀]; field_simp; ring
  rw [e, map_mul, map_mul, Valuation.map_neg, map_inv₀, map_inv₀, hx, vc1 Q hc, inv_one, mul_one, mul_one]
  exact h

theorem val_div {Q : HPlace K L} {x y : L} {c e : K} (hxy : ArtinSchreierPicard.Val Q (x * y) e) (hx : ArtinSchreierPicard.Val Q x c) (hc : c ≠ 0) :
    ArtinSchreierPicard.Val Q y (c⁻¹ * e) := by
  have hx0 : x ≠ 0 := by
    intro h0; have := vx1 hx hc; rw [h0, map_zero] at this; exact zero_ne_one this
  have := APEv.val_mul (val_inv hx hc) hxy
  rwa [← mul_assoc, inv_mul_cancel₀ hx0, one_mul] at this

theorem val_pow {Q : HPlace K L} {x : L} {c : K} (h : ArtinSchreierPicard.Val Q x c) (n : ℕ) : ArtinSchreierPicard.Val Q (x ^ n) (c ^ n) := by
  induction n with
  | zero => simpa using APEv.val_const Q 1
  | succ n ih => rw [pow_succ, pow_succ]; exact APEv.val_mul ih h

end V
end ChartUniformizer

namespace ChartUniformizer
section T
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem unit_of_r {c : b.O} (hr : b.r c ≠ 0) : IsUnit c := by
  have : IsLocalHom b.r := b.ok.1.2.2
  exact isUnit_of_map_unit b.r c (isUnit_iff_ne_zero.2 hr)

theorem chartChange_values_transfer (M : GaussModel b F) (w : M.SpecialFibrePlace) {u u' δ : F}
    (hV : ∀ i, ∀ a ∈ IntegralOverChart b u', a ∈ M.V i) (hVu : ∀ i, ∀ a ∈ IntegralOverChart b u, a ∈ M.V i)
    (hδ : δ ∈ IntegralOverChart b u) (hδ1 : w.2.1.valuation (M.red w.1 δ) = 1)
    (hN : ∀ a ∈ IntegralOverChart b u', ∃ N : ℕ, δ ^ N * a ∈ IntegralOverChart b u) (Q : HPlace Ω F)
    (hQ : ∀ a ∈ IntegralOverChart b u, ∃ c : b.O, ArtinSchreierPicard.Val Q a c.1 ∧ ArtinSchreierPicard.Val w.2 (M.red w.1 a) (b.r c)) :
    ∀ a ∈ IntegralOverChart b u', ∃ c : b.O, ArtinSchreierPicard.Val Q a c.1 ∧ ArtinSchreierPicard.Val w.2 (M.red w.1 a) (b.r c) := by
  intro a ha
  obtain ⟨N, hNa⟩ := hN a ha
  obtain ⟨c1, hQ1, hw1⟩ := hQ δ hδ
  obtain ⟨c2, hQ2, hw2⟩ := hQ _ hNa
  have hr1 : b.r c1 ≠ 0 := by
    intro h0
    have hv := vx1 hw1
    rw [h0] at hw1
    have : w.2.1.valuation (M.red w.1 δ - algebraMap κ _ 0) < 1 := hw1
    rw [map_zero, sub_zero, hδ1] at this
    exact lt_irrefl _ this
  obtain ⟨v1, hv1⟩ := unit_of_r hr1
  have hc10 : (c1 : Ω) ≠ 0 := by
    intro h0; apply hr1; rw [show c1 = 0 from Subtype.ext h0, map_zero]
  have hinv : ((↑(v1⁻¹) : b.O) : Ω) = (c1 : Ω)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hv1]
    show ((↑(v1⁻¹ * v1) : b.O) : Ω) = 1
    rw [inv_mul_cancel]; rfl
  have hrinv : b.r (↑(v1⁻¹) : b.O) = (b.r c1)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hv1, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  refine ⟨(↑(v1⁻¹) : b.O) ^ N * c2, ?_, ?_⟩
  · have h1 := val_div hQ2 (val_pow hQ1 N) (pow_ne_zero _ hc10)
    have e : (((↑(v1⁻¹) : b.O) ^ N * c2 : b.O) : Ω) = ((c1 : Ω) ^ N)⁻¹ * (c2 : Ω) := by
      rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hinv, inv_pow]
    rw [e]; exact h1
  · have hδV := hVu w.1 δ hδ
    have haV := hV w.1 a ha
    have e1 := (pow_mem_and_red_pow₂ M hδV N)
    have e2 := (mul_mem_and_red_mul₂ M e1.1 haV)
    rw [e2.2, e1.2] at hw2
    have h1 := val_div hw2 (val_pow hw1 N) (pow_ne_zero _ hr1)
    rw [map_mul, map_pow, hrinv, inv_pow]; exact h1

theorem sm (M : GaussModel b F) (w w' : M.SpecialFibrePlace) {u u' δ : F}
    (hV : ∀ i, ∀ a ∈ IntegralOverChart b u', a ∈ M.V i) (hVu : ∀ i, ∀ a ∈ IntegralOverChart b u, a ∈ M.V i)
    (hδ : δ ∈ IntegralOverChart b u) (hδ1 : w.2.1.valuation (M.red w.1 δ) = 1)
    (hN : ∀ a ∈ IntegralOverChart b u', ∃ N : ℕ, δ ^ N * a ∈ IntegralOverChart b u)
    (hS : ∀ a ∈ IntegralOverChart b u, ∃ c, ArtinSchreierPicard.Val w.2 (M.red w.1 a) c ∧ ArtinSchreierPicard.Val w'.2 (M.red w'.1 a) c) :
    ∀ a ∈ IntegralOverChart b u', ∃ c, ArtinSchreierPicard.Val w.2 (M.red w.1 a) c ∧ ArtinSchreierPicard.Val w'.2 (M.red w'.1 a) c := by
  intro a ha
  obtain ⟨N, hNa⟩ := hN a ha
  obtain ⟨c1, hw1, hw1'⟩ := hS δ hδ
  obtain ⟨c2, hw2, hw2'⟩ := hS _ hNa
  have hr1 : c1 ≠ 0 := by
    intro h0
    rw [h0] at hw1
    have : w.2.1.valuation (M.red w.1 δ - algebraMap κ _ 0) < 1 := hw1
    rw [map_zero, sub_zero, hδ1] at this
    exact lt_irrefl _ this
  refine ⟨(c1 ^ N)⁻¹ * c2, ?_, ?_⟩
  · have e1 := pow_mem_and_red_pow₂ M (hVu w.1 δ hδ) N
    have e2 := mul_mem_and_red_mul₂ M e1.1 (hV w.1 a ha)
    rw [e2.2, e1.2] at hw2
    exact val_div hw2 (val_pow hw1 N) (pow_ne_zero _ hr1)
  · have e1 := pow_mem_and_red_pow₂ M (hVu w'.1 δ hδ) N
    have e2 := mul_mem_and_red_mul₂ M e1.1 (hV w'.1 a ha)
    rw [e2.2, e1.2] at hw2'
    exact val_div hw2' (val_pow hw1' N) (pow_ne_zero _ hr1)

theorem unif (M : GaussModel b F) (w : M.SpecialFibrePlace) {u u' δ : F}
    (hV : ∀ i, ∀ a ∈ IntegralOverChart b u', a ∈ M.V i) (hVu : ∀ i, ∀ a ∈ IntegralOverChart b u, a ∈ M.V i)
    (hδ1 : w.2.1.valuation (M.red w.1 δ) = 1)
    (hN : ∀ a ∈ IntegralOverChart b u', ∃ N : ℕ, δ ^ N * a ∈ IntegralOverChart b u) (hδ : δ ∈ IntegralOverChart b u) :
    (∃ a ∈ IntegralOverChart b u', IsUnif w.2 (M.red w.1 a)) → ∃ a ∈ IntegralOverChart b u, IsUnif w.2 (M.red w.1 a) := by
  rintro ⟨a, ha, hu⟩
  obtain ⟨N, hNa⟩ := hN a ha
  refine ⟨_, hNa, ?_⟩
  have e1 := pow_mem_and_red_pow₂ M (hVu w.1 δ hδ) N
  have e2 := mul_mem_and_red_mul₂ M e1.1 (hV w.1 a ha)
  rw [e2.2, e1.2]
  have hv : w.2.1.valuation (M.red w.1 δ ^ N * M.red w.1 a) = w.2.1.valuation (M.red w.1 a) := by
    rw [map_mul, map_pow, hδ1, one_pow, one_mul]
  exact ⟨hv ▸ hu.1, fun x hx => hv ▸ hu.2 x hx⟩

end T
end ChartUniformizer
end PadicSections.G.LocalCurveModels
