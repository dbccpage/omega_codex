import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.BasePointsAndChords
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def LeadingCoefficientUnitCriterion : Prop := ∀ (l r : ℕ) [Fact l.Prime] (O K : Type) [NormedCommRing O] [NormedCommRing K] (D : PolarGapData r O)
    (C : PolarGapLaurentChart D ℂ_[l] K) (a : K), ‖a‖ ≤ 1 → (∀ j, ∃ i₀, ‖C.co a j i₀‖ = 1 ∧ ∀ i < i₀, ‖C.co a j i‖ < 1) → ∃ b, ‖b‖ ≤ 1 ∧ a * b = 1

section I
variable {l r : ℕ} [Fact l.Prime] {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D ℂ_[l] K)

theorem norm_coeff_le_one_of_norm_le_one {x : K} (hx : ‖x‖ ≤ 1) (j : Fin (r + 1)) (i : ℤ) : ‖C.co x j i‖ ≤ 1 := (C.nr x 1 zero_le_one).1 hx j i

theorem norm_cover_const_le₂ (s : ℂ_[l]) : ‖C.c s‖ ≤ ‖s‖ :=
  (C.nr _ _ (norm_nonneg s)).2 fun j i => by rw [C.cs]; split_ifs <;> simp

theorem hasPowerCoefficients_add (m : ℕ) {δ : ℝ} (hl : ‖(l : ℂ_[l])‖ ≤ δ) {a a' b b' : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (h1 : HasPowerCoefficients C (l ^ m) δ a a') (h2 : HasPowerCoefficients C (l ^ m) δ b b') : HasPowerCoefficients C (l ^ m) δ (a + b) (a' + b') := by
  intro j i
  rw [map_add, map_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply]
  have e : C.co a' j i + C.co b' j i - (C.co a j i + C.co b j i) ^ l ^ m = (C.co a' j i - C.co a j i ^ l ^ m) +
      ((C.co b' j i - C.co b j i ^ l ^ m) + -((C.co a j i + C.co b j i) ^ l ^ m - C.co a j i ^ l ^ m - C.co b j i ^ l ^ m)) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1 j i) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h2 j i) ?_)))
  rw [norm_neg]
  exact (norm_add_pow_prime_pow_sub_le₂ l m (norm_coeff_le_one_of_norm_le_one C ha j i) (norm_coeff_le_one_of_norm_le_one C hb j i)).trans hl

theorem hasPowerCoefficients_sub (m : ℕ) {δ : ℝ} (hl : ‖(l : ℂ_[l])‖ ≤ δ) {a a' b b' : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (h1 : HasPowerCoefficients C (l ^ m) δ a a') (h2 : HasPowerCoefficients C (l ^ m) δ b b') : HasPowerCoefficients C (l ^ m) δ (a - b) (a' - b') := by
  intro j i
  rw [map_sub, map_sub, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
  have hx : ‖C.co a j i - C.co b j i‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_coeff_le_one_of_norm_le_one C ha j i) (by rw [norm_neg]; exact norm_coeff_le_one_of_norm_le_one C hb j i))
  have e : C.co a' j i - C.co b' j i - (C.co a j i - C.co b j i) ^ l ^ m = (C.co a' j i - C.co a j i ^ l ^ m) +
      (-(C.co b' j i - C.co b j i ^ l ^ m) + (((C.co a j i - C.co b j i) + C.co b j i) ^ l ^ m - (C.co a j i - C.co b j i) ^ l ^ m - C.co b j i ^ l ^ m)) := by
    ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1 j i) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    (by rw [norm_neg]; exact h2 j i) ?_)))
  exact (norm_add_pow_prime_pow_sub_le₂ l m hx (norm_coeff_le_one_of_norm_le_one C hb j i)).trans hl

theorem hasPowerCoefficients_const {q : ℕ} (hq : q ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) {s s' : ℂ_[l]} (h : ‖s' - s ^ q‖ ≤ δ) : HasPowerCoefficients C q δ (C.c s) (C.c s') := by
  intro j i
  rw [C.cs, C.cs]
  split_ifs
  · exact h
  · simpa [zero_pow hq] using hδ
end I

theorem hasPowerCoefficients_self {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} (S : Sv P r) (x : S.K)
    (hx : ‖x‖ ≤ 1) (hk : ∀ j n, S.C.co x j n ∈ k.1) : HasPowerCoefficients S.C (l ^ (2 * f)) ρ x x := by
  intro j i
  have hc := ((P.cs ⟨_, hk j i⟩).2.2.2.2.1 (norm_coeff_le_one_of_norm_le_one S.C hx j i)).2.2
  rw [norm_sub_rev]
  exact hc

end PadicSections.G.LocalCurveModels
