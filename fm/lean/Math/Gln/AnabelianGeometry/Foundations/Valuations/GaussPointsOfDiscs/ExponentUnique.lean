import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPointsOfDiscs.NoAlgebraicRelation
import Gln.AnabelianGeometry.Foundations.Valuations.SupremumNorm.FiniteOverTranscendental
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

namespace GaussNormIndependence
open GaussValuationMembership
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

omit [Fact l.Prime] in
theorem exists_prod_sub_eq_const_mul_principal_unit {f : F} {V : ValuationSubring F}
    (H : ∀ a : Ω, ∃ a' : Ω, V.valuation (f - algebraMap Ω F a') < V.valuation (f - algebraMap Ω F a))
    (s : Multiset Ω) : ∃ (lam : Ω) (w : F), lam ≠ 0 ∧ V.valuation (w - 1) < 1 ∧
      (s.map fun a => f - algebraMap Ω F a).prod = algebraMap Ω F lam * w := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, 1, one_ne_zero, by simp, by simp⟩
  | cons a s ih =>
    obtain ⟨lam, w, hl, hw, hp⟩ := ih
    obtain ⟨a', ha'⟩ := H a
    have hne : a' ≠ a := by rintro rfl; exact lt_irrefl _ ha'
    have hd : a' - a ≠ 0 := sub_ne_zero.2 hne
    have hD : algebraMap Ω F (a' - a) ≠ 0 := (_root_.map_ne_zero _).2 hd
    have e1 : algebraMap Ω F (a' - a) = (f - algebraMap Ω F a) + -(f - algebraMap Ω F a') := by
      rw [map_sub]; ring
    have hv : V.valuation (algebraMap Ω F (a' - a)) = V.valuation (f - algebraMap Ω F a) := by
      rw [e1, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg]; exact ha')]
    refine ⟨(a' - a) * lam, (1 + (f - algebraMap Ω F a') / algebraMap Ω F (a' - a)) * w,
      mul_ne_zero hd hl, ?_, ?_⟩
    · have hne2 : f - algebraMap Ω F a ≠ 0 := by
        intro h0; rw [h0, map_zero] at ha'; exact not_lt_zero ha'
      have hsm : V.valuation ((f - algebraMap Ω F a') / algebraMap Ω F (a' - a)) < 1 := by
        rw [map_div₀, hv, div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hne2))]
        exact ha'
      rw [mul_comm]; exact one_add_small hw hsm
    · rw [Multiset.map_cons, Multiset.prod_cons, hp, map_mul]
      have e2 : f - algebraMap Ω F a = algebraMap Ω F (a' - a) * (1 + (f - algebraMap Ω F a') / algebraMap Ω F (a' - a)) := by
        field_simp; rw [map_sub]; ring
      rw [e2]; ring

omit [Fact l.Prime] in
theorem exists_prod_sub_eq_const_mul_pow_mul_unit {f : F} {V : ValuationSubring F} {a₀ : Ω}
    (Hr : ∀ r : Ω, V.valuation (f - algebraMap Ω F a₀) ≠ V.valuation (algebraMap Ω F r))
    (s : Multiset Ω) : ∃ (lam : Ω) (m : ℕ) (w : F), lam ≠ 0 ∧ V.valuation (w - 1) < 1 ∧
      (s.map fun a => f - algebraMap Ω F a).prod = algebraMap Ω F lam * (f - algebraMap Ω F a₀) ^ m * w := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, 0, 1, one_ne_zero, by simp, by simp⟩
  | cons a s ih =>
    obtain ⟨lam, m, w, hl, hw, hp⟩ := ih
    rw [Multiset.map_cons, Multiset.prod_cons, hp]
    by_cases ha : a = a₀
    · subst ha
      exact ⟨lam, m + 1, w, hl, hw, by ring⟩
    · have hd : a₀ - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
      have hD : algebraMap Ω F (a₀ - a) ≠ 0 := (_root_.map_ne_zero _).2 hd
      have hz0 : f - algebraMap Ω F a₀ ≠ 0 := by
        intro h0; apply Hr 0; simp [h0]
      have hZ : V.valuation (f - algebraMap Ω F a₀) ≠ 0 := (Valuation.ne_zero_iff _).2 hz0
      have hDv : V.valuation (algebraMap Ω F (a₀ - a)) ≠ 0 := (Valuation.ne_zero_iff _).2 hD
      have e0 : f - algebraMap Ω F a = (f - algebraMap Ω F a₀) + algebraMap Ω F (a₀ - a) := by
        rw [map_sub]; ring
      rcases lt_or_gt_of_ne (Hr (a₀ - a)) with hlt | hlt
      · refine ⟨(a₀ - a) * lam, m, (1 + (f - algebraMap Ω F a₀) / algebraMap Ω F (a₀ - a)) * w,
          mul_ne_zero hd hl, ?_, ?_⟩
        · have hsm : V.valuation ((f - algebraMap Ω F a₀) / algebraMap Ω F (a₀ - a)) < 1 := by
            rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 hDv)]; exact hlt
          rw [mul_comm]; exact one_add_small hw hsm
        · rw [e0, map_mul]; field_simp; ring
      · refine ⟨lam, m + 1, (1 + algebraMap Ω F (a₀ - a) / (f - algebraMap Ω F a₀)) * w, hl, ?_, ?_⟩
        · have hsm : V.valuation (algebraMap Ω F (a₀ - a) / (f - algebraMap Ω F a₀)) < 1 := by
            rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 hZ)]; exact hlt
          rw [mul_comm]; exact one_add_small hw hsm
        · rw [e0]; field_simp; ring

theorem indep {f : F} {V : ValuationSubring F} {a₀ : Ω}
    (Hr : ∀ r : Ω, V.valuation (f - algebraMap Ω F a₀) ≠ V.valuation (algebraMap Ω F r))
    {lam lam' : Ω} (hl : lam ≠ 0) (hl' : lam' ≠ 0) {m m' : ℕ}
    (hΩ : IsAlgClosed Ω) (h : V.valuation (algebraMap Ω F lam * (f - algebraMap Ω F a₀) ^ m) =
      V.valuation (algebraMap Ω F lam' * (f - algebraMap Ω F a₀) ^ m')) : m = m' := by
  have key : ∀ (x y : Ω) (p q : ℕ), x ≠ 0 → y ≠ 0 → p < q →
      V.valuation (algebraMap Ω F x * (f - algebraMap Ω F a₀) ^ p) ≠
        V.valuation (algebraMap Ω F y * (f - algebraMap Ω F a₀) ^ q) := by
    intro x y p q hx hy hpq heq
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hpq
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (x / y) (Nat.succ_pos d)
    have hz0 : f - algebraMap Ω F a₀ ≠ 0 := by intro h0; apply Hr 0; simp [h0]
    set Z := V.valuation (f - algebraMap Ω F a₀) with hZdef
    have hZ : Z ≠ 0 := (Valuation.ne_zero_iff _).2 hz0
    have hY : V.valuation (algebraMap Ω F y) ≠ 0 := (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hy)
    rw [map_mul, map_mul, map_pow, map_pow] at heq
    have h2 : V.valuation (algebraMap Ω F x) = V.valuation (algebraMap Ω F y) * Z ^ (d + 1) := by
      have : V.valuation (algebraMap Ω F x) * Z ^ p = (V.valuation (algebraMap Ω F y) * Z ^ (d + 1)) * Z ^ p := by
        rw [heq, mul_assoc, ← pow_add, show d + 1 + p = p + d + 1 by omega]
      exact mul_right_cancel₀ (pow_ne_zero _ hZ) this
    have h3 : Z ^ (d + 1) = V.valuation (algebraMap Ω F ρ) ^ (d + 1) := by
      have e : V.valuation (algebraMap Ω F ρ) ^ (d + 1) =
          V.valuation (algebraMap Ω F x) / V.valuation (algebraMap Ω F y) := by
        rw [← map_pow, ← map_pow, show ρ ^ (d + 1) = x / y from hρ, map_div₀, map_div₀]
      rw [e, h2, mul_div_cancel_left₀ _ hY]
    exact Hr ρ (LtL_powinj (Nat.succ_ne_zero d) h3)
  rcases lt_trichotomy m m' with hlt | heq | hgt
  · exact absurd h (key _ _ _ _ hl hl' hlt)
  · exact heq
  · exact absurd h.symm (key _ _ _ _ hl' hl hgt)

end GaussNormIndependence
end PadicSections.G.LocalCurveModels
