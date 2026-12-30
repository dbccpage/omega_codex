import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.FrobeniusCommutation.PowerRelation
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section E
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K]

theorem laurent_coeff_of (L : Lr r S K) (f : LaurentCoefficientFamily r S) (h : ∃ x, L.co x = f) : L.co (L.of f) = f := by
  unfold Lr.of
  exact epsilon_spec h

theorem norm_single_single_neg_one_le₂ (j j' : Fin (r + 1)) (z : S) (i : ℤ) : ‖(Pi.single j (Pi.single (-1 : ℤ) z) : LaurentCoefficientFamily r S) j' i‖ ≤ ‖z‖ := by
  by_cases hj : j' = j
  · subst hj
    by_cases hi : i = -1
    · subst hi; simp
    · simp [hi]
  · simp [hj]

theorem exists_laurent_coeff_eq_single (L : Lr r S K) (j : Fin (r + 1)) (z : S) : ∃ x, L.co x = Pi.single j (Pi.single (-1 : ℤ) z) := by
  refine (L.rg _).2 ⟨⟨‖z‖, fun j' i => norm_single_single_neg_one_le₂ j j' z i⟩, fun j' => ?_⟩
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atBot]
  refine ⟨-2, fun i hi => ?_⟩
  have hne : i ≠ -1 := by omega
  by_cases hj : j' = j
  · subst hj; simp [hne]
  · simp [hj]

theorem norm_pt_sub_one_le (L : Lr r S K) (j : Fin (r + 1)) (z : S) : ‖L.pt j z - 1‖ ≤ ‖z‖ := by
  have e : L.pt j z - 1 = -L.of (Pi.single j (Pi.single (-1 : ℤ) z)) := by unfold Lr.pt; abel
  rw [e, norm_neg]
  refine (L.nr _ _ (norm_nonneg z)).2 fun j' i => ?_
  rw [laurent_coeff_of L _ (exists_laurent_coeff_eq_single L j z)]
  exact norm_single_single_neg_one_le₂ j j' z i

theorem laurent_coeff_one₃ (L : Lr r S K) (j : Fin (r + 1)) (i : ℤ) : L.co 1 j i = if i = 0 then 1 else 0 := by
  rw [show (1 : K) = L.c 1 from (map_one L.c).symm, L.cs]

theorem coeff_pt_eq (L : Lr r S K) (j j' : Fin (r + 1)) (z : S) (i : ℤ) :
    L.co (L.pt j z) j' i = (if i = 0 then 1 else 0) - (Pi.single j (Pi.single (-1 : ℤ) z) : LaurentCoefficientFamily r S) j' i := by
  unfold Lr.pt
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, laurent_coeff_of L _ (exists_laurent_coeff_eq_single L j z), laurent_coeff_one₃]
end E

theorem hasPowerCoefficients_discPoint {l r : ℕ} [Fact l.Prime] {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D ℂ_[l] K) {q : ℕ} (hq : Odd q) (j : Fin (r + 1)) (w : ℂ_[l]) : HasPowerCoefficients C q 0 (C.pt j w) (C.pt j (w ^ q)) := by
  intro j' i
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  rw [coeff_pt_eq, coeff_pt_eq]
  by_cases hj : j' = j
  · subst hj
    simp only [Pi.single_eq_same]
    by_cases hi1 : i = -1
    · subst hi1; simp [hq.neg_pow]
    · rw [Pi.single_eq_of_ne hi1, Pi.single_eq_of_ne hi1]
      split_ifs <;> simp [zero_pow hq0]
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj]
    split_ifs <;> simp [zero_pow hq0]

theorem hasPowerCoefficients_one {l r : ℕ} [Fact l.Prime] {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D ℂ_[l] K) {q : ℕ} (hq : q ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) : HasPowerCoefficients C q δ 1 1 := by
  intro j i
  rw [laurent_coeff_one₃]
  split_ifs
  · simpa using hδ
  · simpa [zero_pow hq] using hδ

theorem hasPowerCoefficients_prod {l r : ℕ} [Fact l.Prime] {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D ℂ_[l] K) (m : ℕ) {δ : ℝ} (hl : ‖(l : ℂ_[l])‖ ≤ δ) (h1 : ‖(1 : K)‖ ≤ 1) {ι : Type} (s : Finset ι) (a a' : ι → K)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1 ∧ ‖a' i‖ ≤ 1 ∧ HasPowerCoefficients C (l ^ m) δ (a i) (a' i)) :
    ‖∏ i ∈ s, a i‖ ≤ 1 ∧ ‖∏ i ∈ s, a' i‖ ≤ 1 ∧ HasPowerCoefficients C (l ^ m) δ (∏ i ∈ s, a i) (∏ i ∈ s, a' i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨h1, h1, hasPowerCoefficients_one C (pow_pos (Fact.out : l.Prime).pos m).ne' ((norm_nonneg _).trans hl)⟩
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.prod_insert hb]
    obtain ⟨i1, i2, i3⟩ := ih fun i hi => ha i (Finset.mem_insert_of_mem hi)
    obtain ⟨b1, b2, b3⟩ := ha b (Finset.mem_insert_self b s)
    exact ⟨(norm_mul_le _ _).trans (mul_le_one₀ b1 (norm_nonneg _) i1), (norm_mul_le _ _).trans (mul_le_one₀ b2 (norm_nonneg _) i2),
      hasPowerCoefficients_mul C m hl b1 i1 b2 b3 i3⟩

theorem principalUnit_mul₅ {K : Type} [NormedCommRing K] (C : Ce K) {a b : K} (ha : U1 a) (hb : U1 b) : U1 (a * b) := by
  have := C.um.1
  show ‖a * b - 1‖ < 1
  have e : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hb)
  exact (norm_mul_le _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_u1 C hb)).trans_lt ha)

theorem ringClass_one (hN1 : N1) {K : Type} [NormedCommRing K] (C : Ce K) : C.cl 1 = 0 := by
  have h := ((hN1 K C).2.1 1 1 isUnit_one isUnit_one).1
  rw [mul_one] at h
  have h2 : C.cl 1 + 0 = C.cl 1 + C.cl 1 := by rw [add_zero]; exact h
  exact (add_left_cancel h2).symm

theorem principalUnit_prod_and_class_prod (hN1 : N1) {K : Type} [NormedCommRing K] (C : Ce K) {ι : Type} (s : Finset ι) (a : ι → K)
    (ha : ∀ i ∈ s, U1 (a i)) : U1 (∏ i ∈ s, a i) ∧ C.cl (∏ i ∈ s, a i) = ∑ i ∈ s, C.cl (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact ⟨show ‖(1 : K) - 1‖ < 1 by simp, ringClass_one hN1 C⟩
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    obtain ⟨i1, i2⟩ := ih fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have b1 := ha b (Finset.mem_insert_self b s)
    refine ⟨principalUnit_mul₅ C b1 i1, ?_⟩
    rw [((hN1 K C).2.1 _ _ (isUnit_of_principalUnit₃ hN1 C b1) (isUnit_of_principalUnit₃ hN1 C i1)).1, i2]

end PadicSections.G.LocalCurveModels
