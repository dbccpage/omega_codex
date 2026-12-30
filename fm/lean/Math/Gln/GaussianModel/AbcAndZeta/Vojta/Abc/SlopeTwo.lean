import Gln.GaussianModel.AbcAndZeta.Vojta.Abc.WittVanishingOnLine
import Gln.GaussianModel.AbcAndZeta.Vojta.Abc.AuxiliaryPolynomial
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

noncomputable section

namespace Abc

namespace SlopeTwo

section Form

open MvPolynomial WittJet

variable {p : ℕ} {K : Type} [Field K]

variable (p) in
theorem multidegree_eq (α : WittIndex (fun _ : Unit ↦ 2) →₀ ℕ) :
    multidegree p α () = α ⟨(), 0⟩ + α ⟨(), 1⟩ * p := by
  simp [multidegree, Finsupp.weight_eq_sum, Fintype.sum_sigma, coordWeight]

variable (p) in
theorem weight_levelWeight_eq (α : WittIndex (fun _ : Unit ↦ 2) →₀ ℕ) :
    α.weight (levelWeight p _) = α ⟨(), 1⟩ * p := by
  simp [Finsupp.weight_eq_sum, Fintype.sum_sigma, levelWeight]

open Finset in
theorem encard_multidegree_lt (k n : ℕ) :
    {α : WittIndex (fun _ : Unit ↦ 2) →₀ ℕ | α ⟨(), 1⟩ < k ∧ multidegree p α () < n}.encard =
      (∑ j ∈ range k, (n - j * p) : ℕ) := by
  let pairs := (range k).sigma fun j ↦ range (n - j * p)
  let exponent (a : Σ _ : ℕ, ℕ) : WittIndex (fun _ : Unit ↦ 2) →₀ ℕ :=
    .single ⟨(), 0⟩ a.2 + .single ⟨(), 1⟩ a.1
  have bijective : exponent.Bijective := Function.bijective_iff_has_inverse.2
    ⟨fun α ↦ ⟨α ⟨(), 1⟩, α ⟨(), 0⟩⟩, fun _ ↦ by simp [exponent],
      fun _ ↦ by simp [exponent, Finsupp.ext_iff, Sigma.forall]⟩
  calc _ = (pairs : Set (Σ _ : ℕ, ℕ)).encard := by
        rw [← Set.encard_preimage_of_bijective bijective]
        congr 1
        ext
        simp [pairs, multidegree_eq, exponent, Nat.lt_sub_iff_add_lt]
    _ = _ := by simp only [Set.encard_coe_eq_coe_finsetCard, pairs, card_sigma, card_range]

variable [Fact p.Prime]

theorem hasPoleOrderLE_poleOrder_of_level [CharP K p] {D M r : ℕ} (hr : r < p)
    {F : JetRing K fun _ : Unit ↦ 2}
    (degree : ∀ α ∈ F.support, multidegree p α () ∈ Set.Icc (D * p) (M * p))
    (level : F ∈ weightLE K (levelWeight p _) (D * p)) {e : Unit → ℤ}
    (he : ∀ k, (e k).natAbs ≤ r) : HasPoleOrderLE p (poleOrder D D M e) e F := by
  obtain rfl | ne := eq_or_ne e 0
  · simpa [poleOrder] using hasPoleOrderLE_zero
  refine .of_multidegreeComponent fun α hα ↦ ?_
  obtain ⟨lower, upper⟩ := degree α hα
  set d := multidegree p α
  set G := multidegreeComponent p d F
  have form (β) (hβ : β ∈ G.support) : multidegree p β = d :=
    weightedHomogeneousComponent_isWeightedHomogeneous d F (mem_support_iff.1 hβ)
  have min_le : min (D * e ()) (M * e ()) * p ≤ d () * e () := by
    zify at lower upper
    obtain nonneg | nonpos := le_total 0 (e ())
    · grw [min_le_left, mul_right_comm, lower]
    · grw [min_le_right, mul_right_comm, mul_le_mul_of_nonpos_right upper nonpos]
  have le_weight : D * p ≤ poleOrder D D M e * p ^ 1 + d.weight e := by
    simpa [poleOrder, ne, Finsupp.weight_eq_sum] using by linarith
  let n (k) := (p + e k).toNat
  have low (β) (hβ : β ∈ (slicePullback p n () G).support) :
      multidegree p β () ≤ β ⟨(), 0⟩ + (poleOrder D D M e * p ^ 1 + d.weight e) := by
    have level_le : β.weight (levelWeight p _) ≤ D * p := pullback_mem_weightLE_levelWeight _
      (weightedHomogeneousComponent_mem_restrictSupport level ..) hβ
    rw [weight_levelWeight_eq] at level_le
    grw [multidegree_eq, level_le, ← le_weight]
    rfl
  have e_ne : e () ≠ 0 := fun zero ↦ ne (funext fun _ ↦ zero)
  have n_eq (k) : (n k : ℤ) = p ^ 1 + e k := by grind
  exact hasPoleOrderLE_of_slicePullback form one_ne_zero hr he e_ne n_eq low

theorem exists_isAuxiliary [CharP K p] {r : ℕ} (hr : r < p) : ∃ P : JetRing K fun _ : Unit ↦ 2,
    IsAuxiliary p 3 r (fun (c : Fin 2) j ↦ C (Nat.cast c) + X j) (fun _ ↦ poleOrder 2 2 3) P ∧
      P ∈ weightLE K (levelWeight p _) (2 * p) := by
  let below (n : ℕ) : Set (WittIndex (fun _ : Unit ↦ 2) →₀ ℕ) :=
    {α | α ⟨(), 1⟩ < 3 ∧ multidegree p α () < n}
  have fewer : 2 * (below (2 * p)).encard < (below (3 * p + 1)).encard := by
    simp only [below, encard_multidegree_lt, Finset.sum_range_succ, Finset.sum_range_zero]
    exact mod_cast by omega
  let shift (c : Fin 2) :=
    WittJet.translate (K := K) (fun _ : Unit ↦ 2) fun _ ↦ (c : WittVector p K)
  let condition (c : Fin 2 × below (2 * p)) := lcoeff K c.2.1 ∘ₗ (shift c.1).toLinearMap
  obtain ⟨P, mem, ne_zero, solves⟩ := exists_ne_zero_forall_eq_zero_of_card_lt condition
    (S := below (3 * p + 1)) (by simpa using fewer)
  have degree_le : P ∈ weightLE K (coordWeight p _ (Finsupp.single · 1)) (.single () (3 * p)) :=
    fun α hα _ ↦ by simpa using! Nat.le_of_lt_succ (mem hα).2
  have level_le : P ∈ weightLE K (levelWeight p _) (2 * p) := mem_weightLE.2 fun α hα ↦ by
    grw [weight_levelWeight_eq, Nat.le_of_lt_succ (mem hα).1]
  have lower (c α) (hα : α ∈ (shift c P).support) : 2 * p ≤ multidegree p α () := by
    by_contra! lt
    have lt_three : α ⟨(), 1⟩ < 3 := by nlinarith [multidegree_eq p α]
    exact mem_support_iff.1 hα (solves (c, ⟨α, lt_three, lt⟩))
  have upper (c α) (hα : α ∈ (shift c P).support) : multidegree p α () ≤ 3 * p := by
    simpa using! translate_mem_weightLE bot_le _ degree_le hα ()
  refine ⟨P, ⟨ne_zero, fun α hα _ ↦ by simpa using! degree_le hα (), fun c _ ↦ ?_⟩, level_le⟩
  exact hasPoleOrderLE_poleOrder_of_level hr
    (fun α hα ↦ ⟨lower c α hα, upper c α hα⟩) (pullback_mem_weightLE_levelWeight _ level_le)

end Form

open Module Real NumberField WittVanishing OrderWithModulus WittJet

variable {r : ℕ} (hr : 2 ^ 9 ≤ r)
include hr

abbrev formBounds : FormBounds where
  m := 1
  D := 2
  M := 3
  r := r
  e := r
  X := 4 * r ^ 2
  D_le := by omega
  M_mem := ⟨by omega, by nlinarith⟩
  le_r := by omega
  e_mem := ⟨by omega, le_rfl⟩
  mul_le := by nlinarith
  pole_le := le_trans (by nlinarith) (Nat.le_self_pow two_ne_zero _)
  exists_isAuxiliary p _ K _ _ hp := by
    obtain ⟨P, hP, level_le⟩ := exists_isAuxiliary (p := p) (K := K) (r := r) (by nlinarith)
    exact ⟨P, hP, .inr ⟨rfl, by simpa using level_le⟩⟩

variable {F : Type} [Field F] [NumberField F] {x : F}

theorem mul_absLogHeight₁_sub_two_mul_lt (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) (large :
    (4 * r ^ 2 : ℕ) ^ r ^ 9 * (1 + log (finrank ℚ F)) ^ logDegreeExponent 2 ≤ absLogHeight₁ x) :
    r * (absLogHeight₁ x - 2 * (logRadical x + logRootDiscr F)) <
      300 * (absLogHeight₁ x + logRootDiscr F) := by
  set h := absLogHeight₁ x
  set δ := logRootDiscr F
  set φ := (criticalValues F 2).minkowskiThreshold
  set L := 1 + log (finrank ℚ F)
  have exponent_le : 2 ^ 40 * (100 * (r * r) + 8) * (1 + 1) * (2 * 1 + 7) ≤ r ^ 9 :=
    calc _ ≤ (2 ^ 9) ^ 7 * r ^ 2 := by nlinarith only [hr]
      _ ≤ r ^ 9 := by grw [hr, ← pow_add]
  have lt : (2 * 2 - 3) * h < 2 * (logRadical x + placeAverage (·.differentSize ℚ)) +
      15 * (3 + 1) * (h / r + φ / r + 2) :=
    FormBounds.mul_sub_lt (B := formBounds hr) exponent_le
      (smallInterpolantsAbove_criticalValues F 2) hx₀ hx₁ (by fun_prop)
      modulusSize_criticalValues_two_le large
  rw [placeAverage_differentSize, logRootDiscr_rat] at lt
  have φ_le : φ ≤ 8 * L + δ + 2 ^ 2 * δ := mod_cast minkowskiThreshold_criticalValues_le F 2
  have one_le : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have le_r : (512 : ℝ) ≤ r := mod_cast hr
  have mul_le : r * L ≤ h := by
    grw [← large]
    gcongr ?_ * ?_
    · exact_mod_cast le_trans (by nlinarith only [hr]) (Nat.le_self_pow (by positivity) _)
    · exact le_self_pow₀ one_le (by norm_num [logDegreeExponent])
  calc _ < r * (60 * (h / r + φ / r + 2)) := by gcongr; linarith
    _ = 60 * (h + φ + 2 * r) := by field
    _ ≤ _ := by nlinarith only [φ_le, mul_le, one_le, le_r]

theorem pow_le {e : ℕ} (he : 11 ≤ e) : (4 * r ^ 2) ^ r ^ 9 ≤ 2 ^ r ^ e :=
  calc _ = ((2 * r) ^ 2) ^ r ^ 9 := by ring
    _ ≤ ((2 ^ (2 * r)) ^ 2) ^ r ^ 9 := by grw [← Nat.lt_two_pow_self]
    _ ≤ (2 ^ r ^ 2) ^ r ^ 9 := by grw [← pow_mul 2 _ 2, show 2 * r * 2 ≤ r ^ 2 by nlinarith]
    _ = 2 ^ r ^ 11 := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) he)

end SlopeTwo

open Module Real NumberField WittVanishing

theorem absLogHeight₁_le_slope_two (t : ℕ) {e : ℕ} (he : 11 ≤ e) {F : Type} [Field F]
    [NumberField F] {x : F} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    absLogHeight₁ x ≤ (2 + 1 / ((t : ℝ) + 1)) * (logRadical x + logRootDiscr F) +
      2 ^ (4096 * (t + 1)) ^ e * (1 + log (finrank ℚ F)) ^ 2 ^ 60 := by
  obtain ⟨r, hr⟩ : ∃ r, r = 4096 * (t + 1) := ⟨_, rfl⟩
  have le_r : 2 ^ 9 ≤ r := by omega
  set L := 1 + log (finrank ℚ F)
  have one_le : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  generalize error_eq : (4 * r ^ 2 : ℕ) ^ r ^ 9 * L ^ logDegreeExponent 2 = error
  have error_le : error ≤ 2 ^ r ^ e * L ^ logDegreeExponent 2 :=
    error_eq ▸ mul_le_mul_of_nonneg_right (mod_cast SlopeTwo.pow_le le_r he) (by positivity)
  grw [← hr, ← show logDegreeExponent 2 ≤ 2 ^ 60 by norm_num [logDegreeExponent], ← error_le]
  set R := logRadical x + logRootDiscr F
  have R_nonneg : 0 ≤ R := add_nonneg truncatedCount_nonneg (logRootDiscr_nonneg F)
  obtain small | large := le_total (absLogHeight₁ x) error
  · exact le_add_of_nonneg_of_le (by positivity) small
  have excess_lt : r * (absLogHeight₁ x - 2 * R) < 300 * (absLogHeight₁ x + R) := by
    grw [SlopeTwo.mul_absLogHeight₁_sub_two_mul_lt le_r hx₀ hx₁ (error_eq.trans_le large)]
    gcongr
    exact le_add_of_nonneg_left truncatedCount_nonneg
  have height_le : absLogHeight₁ x * (t + 1) ≤ (2 * (t + 1) + 1) * R := by
    push_cast [hr] at excess_lt
    nlinarith only [excess_lt, absLogHeight₁_nonneg x, R_nonneg, t.cast_nonneg (α := ℝ)]
  refine le_add_of_le_of_nonneg ?_ (error_eq ▸ by positivity)
  rwa [add_div' _ _ _ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]

end Abc
