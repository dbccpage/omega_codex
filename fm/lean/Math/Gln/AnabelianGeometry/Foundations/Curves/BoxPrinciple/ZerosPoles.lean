import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed

namespace PadicSections
namespace G
namespace NrDirB

open B

section Grp

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

theorem zpow_le_of_le {a : Γ} (ha : a ≠ 0) (h1 : a < 1) {m n : ℤ} (h : n ≤ m) : a ^ m ≤ a ^ n := by
  have e : a ^ m = a ^ n * a ^ (m - n) := by rw [← zpow_add₀ ha]; ring_nf
  rw [e]
  have : a ^ (m - n) ≤ 1 := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, m - n = k := ⟨(m - n).toNat, by omega⟩
    rw [hk, zpow_natCast]; exact pow_le_one₀ zero_le h1.le
  exact mul_le_of_le_one_right' this

theorem zpow_lt_of_lt {a : Γ} (ha : a ≠ 0) (h1 : a < 1) {m n : ℤ} (h : n < m) : a ^ m < a ^ n := by
  have e : a ^ m = a ^ n * a ^ (m - n) := by rw [← zpow_add₀ ha]; ring_nf
  rw [e]
  have : a ^ (m - n) < 1 := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, m - n = (k + 1 : ℕ) := ⟨(m - n - 1).toNat, by omega⟩
    rw [hk, zpow_natCast]; exact pow_lt_one₀ zero_le h1 (by omega)
  have h0 : a ^ n ≠ 0 := zpow_ne_zero n ha
  calc a ^ n * a ^ (m - n) < a ^ n * 1 := by
        exact mul_lt_mul_of_pos_left this (zero_lt_iff.2 h0)
    _ = a ^ n := mul_one _

end Grp

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem one_le_of_lt_one (V : HPlace k F) {t : F} (ht : IsUnif V t) {d : ℤ}
    (h : V.1.valuation t ^ d < 1) : 1 ≤ d := by
  by_contra hd
  have := zpow_le_of_le (Voc_unif_ne_zero V ht) ht.1 (show d ≤ 0 by omega)
  rw [zpow_zero] at this
  exact absurd h (not_lt.2 this)

theorem pole_sub_one (V : HPlace k F) {t : F} (ht : IsUnif V t) {f : F} {s D : ℤ}
    (hf : V.1.valuation f = V.1.valuation t ^ s) (hD : V.1.valuation (f - 1) = V.1.valuation t ^ D) :
    max 0 (-D) ≤ max 0 (-s) := by
  rcases le_or_gt 0 D with h | h
  · simp [max_eq_left (show -D ≤ 0 by omega)]
  have ht0 := Voc_unif_ne_zero V ht
  have h1 : 1 < V.1.valuation (f - 1) := by
    rw [hD]; have := zpow_lt_of_lt ht0 ht.1 h; rwa [zpow_zero] at this
  have h2 : V.1.valuation (f - 1) ≤ max (V.1.valuation f) (V.1.valuation 1) := by
    rw [sub_eq_add_neg, ← Valuation.map_neg _ (1 : F)]; exact V.1.valuation.map_add _ _
  rw [Valuation.map_one] at h2
  have h3 : V.1.valuation (f - 1) ≤ V.1.valuation f := by
    rcases le_total (V.1.valuation f) 1 with h4 | h4
    · rw [max_eq_right h4] at h2; exact absurd h2 (not_le.2 h1)
    · rwa [max_eq_left h4] at h2
  rw [hD, hf] at h3
  have : s ≤ D := by
    by_contra hs; exact absurd h3 (not_le.2 (zpow_lt_of_lt ht0 ht.1 (by omega)))
  omega

variable [IsAlgClosed k]

theorem card_le_poles (hF : IsFunField k F) {g : F} (hg : g ≠ 0) {D : HDiv k F} (hD : IsDivOf k F g D)
    (X : Finset (HPlace k F)) (hX : ∀ x ∈ X, x.1.valuation g < 1) :
    (X.card : ℤ) ≤ D.sum (fun _ n => max 0 (-n)) := by
  obtain ⟨-, hu, -, -, -, hdeg, -⟩ := V.CBaseT_base k F hF
  have h0 : HDiv.deg D = 0 := V.principal_degree_zero_of_riemannRoch V.CBaseT_base K.riemannRoch_algClosed k F hF D ⟨g, hg, hD⟩
  have h0' : D.sum (fun _ n => n) = 0 := by
    rw [← h0]; unfold HDiv.deg; congr 1; funext V n; rw [hdeg V]; simp
  have hpos : ∀ x ∈ X, 1 ≤ D x := by
    intro x hx
    obtain ⟨t, ht⟩ := hu x
    exact one_le_of_lt_one x ht (by rw [← hD x t ht]; exact hX x hx)
  have hsub : X ⊆ D.support := fun x hx => by
    rw [Finsupp.mem_support_iff]; have := hpos x hx; omega
  have hsplit : D.sum (fun _ n => n) = D.sum (fun _ n => max 0 n) - D.sum (fun _ n => max 0 (-n)) := by
    unfold Finsupp.sum; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun V _ => ?_
    show D V = max 0 (D V) - max 0 (-(D V))
    rcases le_total 0 (D V) with h | h
    · rw [max_eq_right h, max_eq_left (by omega)]; ring
    · rw [max_eq_left h, max_eq_right (by omega)]; ring
  have hX1 : (X.card : ℤ) ≤ ∑ x ∈ X, max 0 (D x) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_le_sum fun x hx => by have := hpos x hx; simp; omega
  have hX2 : ∑ x ∈ X, max 0 (D x) ≤ D.sum (fun _ n => max 0 n) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => le_max_left _ _
  linarith

theorem valuation_mul_sub_one_lt_one₇ (V : HPlace k F) {a b : F} (ha : V.1.valuation (a - 1) < 1)
    (hb : V.1.valuation (b - 1) < 1) : V.1.valuation (a * b - 1) < 1 := by
  have hva : V.1.valuation a = 1 := by
    have := Valuation.map_add_eq_of_lt_left V.1.valuation
      (show V.1.valuation (a - 1) < V.1.valuation (1 : F) by rw [Valuation.map_one]; exact ha)
    rwa [show (1 : F) + (a - 1) = a by ring, Valuation.map_one] at this
  have e : a * b - 1 = a * (b - 1) + (a - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (V.1.valuation.map_add _ _) (max_lt ?_ ha)
  rw [map_mul, hva, one_mul]; exact hb

theorem valuation_inv_sub_one_lt_one (V : HPlace k F) {a : F} (ha : V.1.valuation (a - 1) < 1) :
    V.1.valuation (a⁻¹ - 1) < 1 := by
  have hva : V.1.valuation a = 1 := by
    have := Valuation.map_add_eq_of_lt_left V.1.valuation
      (show V.1.valuation (a - 1) < V.1.valuation (1 : F) by rw [Valuation.map_one]; exact ha)
    rwa [show (1 : F) + (a - 1) = a by ring, Valuation.map_one] at this
  have ha0 : a ≠ 0 := by intro h; rw [h, Valuation.map_zero] at hva; exact zero_ne_one hva
  have e : a⁻¹ - 1 = -(a - 1) * a⁻¹ := by field_simp; ring
  rw [e, map_mul, Valuation.map_neg, map_inv₀, hva, inv_one, mul_one]; exact ha

theorem valuation_pow_sub_one_lt_one₈ (V : HPlace k F) {a : F} (ha : V.1.valuation (a - 1) < 1) (n : ℕ) :
    V.1.valuation (a ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact valuation_mul_sub_one_lt_one₇ V ih ha

theorem valuation_zpow_sub_one_lt_one (V : HPlace k F) {a : F} (ha : V.1.valuation (a - 1) < 1) (n : ℤ) :
    V.1.valuation (a ^ n - 1) < 1 := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact valuation_pow_sub_one_lt_one₈ V ha m
  · rw [zpow_neg, zpow_natCast]; exact valuation_inv_sub_one_lt_one V (valuation_pow_sub_one_lt_one₈ V ha m)

theorem valuation_prod_sub_one_lt_one₂ (V : HPlace k F) {ι : Type*} (s : Finset ι) (a : ι → F)
    (ha : ∀ i ∈ s, V.1.valuation (a i - 1) < 1) : V.1.valuation (∏ i ∈ s, a i - 1) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact valuation_mul_sub_one_lt_one₇ V (ha i (Finset.mem_insert_self _ _)) (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

end NrDirB
end G
end PadicSections
