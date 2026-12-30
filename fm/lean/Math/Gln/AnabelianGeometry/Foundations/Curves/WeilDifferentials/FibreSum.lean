import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.PoleExpansion

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]

theorem valuation_sub_vl_lt_one (hF : B.IsFunField k L) (y : B.HPlace k L) (t : L) (ht : t ∈ y.1) :
    y.1.valuation (t - algebraMap k L (vl y t)) < 1 :=
  Classical.epsilon_spec (PadicSections.V.CPDeg1_value hF y ht)

theorem sum_fibre_weilDifferential_single_div_sub (hF : B.IsFunField k L) {g : ℤ} {K0 : B.HDiv k L} {om : (B.HPlace k L → L) →ₗ[k] k}
    (hW : WeilDifferentialData k L g K0 om) (t f : L) (Y₀ : Finset (B.HPlace k L))
    (hY : ∀ x ∉ Y₀, t ∈ x.1 ∧ ∀ u, B.IsUnif x u → x.1.valuation f ≤ x.1.valuation u ^ (-(K0 x)))
    (ht : ∀ c : k, t ≠ algebraMap k L c) : ∃ M : B.HPlace k L → ℕ, ∀ c : k,
    (∀ y ∈ Y₀, t ∈ y.1 → c ≠ vl y t) → ∀ S : Finset (B.HPlace k L), (∀ x ∈ S, x ∉ Y₀) →
    (∀ x ∉ Y₀, x.1.valuation (t - algebraMap k L c) < 1 → x ∈ S) →
    ∑ x ∈ S, om (Pi.single x (f / (t - algebraMap k L c))) =
      -(∑ y ∈ Y₀.filter (fun y => t ∉ y.1), ∑ j ∈ Finset.range (M y), c ^ j * om (Pi.single y (f * t⁻¹ ^ (j + 1)))) +
      ∑ y ∈ Y₀.filter (fun y => t ∈ y.1), ∑ j ∈ Finset.range (M y),
        om (Pi.single y (f * (t - algebraMap k L (vl y t)) ^ j)) / (c - vl y t) ^ (j + 1) := by
  have H : ∀ y : B.HPlace k L, ∃ M : ℕ,
      (t ∈ y.1 → ∀ c : k, c ≠ vl y t → om (Pi.single y (f / (t - algebraMap k L c))) =
        -∑ j ∈ Finset.range M, om (Pi.single y (f * (t - algebraMap k L (vl y t)) ^ j)) / (c - vl y t) ^ (j + 1)) ∧
      (t ∉ y.1 → ∀ c : k, om (Pi.single y (f / (t - algebraMap k L c))) =
        ∑ j ∈ Finset.range M, c ^ j * om (Pi.single y (f * t⁻¹ ^ (j + 1)))) := by
    intro y
    by_cases hty : t ∈ y.1
    · obtain ⟨M, hM⟩ := weilDifferential_single_div_sub_eq_neg_sum hW y t f (vl y t) (valuation_sub_vl_lt_one hF y t hty)
      exact ⟨M, fun _ c hc => hM c hc (ht c), fun h => absurd hty h⟩
    · obtain ⟨M, hM⟩ := weilDifferential_single_div_sub_eq_sum_at_pole hW y t f hty
      exact ⟨M, fun h => absurd h hty, fun _ => hM⟩
  choose M hM using H
  refine ⟨M, fun c hc S hS hS2 => ?_⟩
  have hdis : Disjoint S Y₀ := Finset.disjoint_left.2 fun x hx => hS x hx
  have h0 := sum_weilDifferential_single_eq_zero hW (f / (t - algebraMap k L c)) (S ∪ Y₀) (fun x hx u hu => by
    rw [Finset.mem_union, not_or] at hx
    obtain ⟨htx, hfx⟩ := hY x hx.2
    have hle : x.1.valuation (t - algebraMap k L c) ≤ 1 :=
      (x.1.valuation_le_one_iff _).2 (x.1.sub_mem htx (x.2.1 c))
    have h1 : x.1.valuation (t - algebraMap k L c) = 1 :=
      le_antisymm hle (not_lt.1 fun h => hx.1 (hS2 x hx.2 h))
    rw [map_div₀, h1, div_one]
    exact hfx u hu)
  rw [Finset.sum_union hdis, ← Finset.sum_filter_add_sum_filter_not Y₀ (fun y => t ∈ y.1)] at h0
  have e1 : ∑ y ∈ Y₀.filter (fun y => t ∈ y.1), om (Pi.single y (f / (t - algebraMap k L c))) =
      -∑ y ∈ Y₀.filter (fun y => t ∈ y.1), ∑ j ∈ Finset.range (M y),
        om (Pi.single y (f * (t - algebraMap k L (vl y t)) ^ j)) / (c - vl y t) ^ (j + 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_filter] at hy
    exact (hM y).1 hy.2 c (hc y hy.1 hy.2)
  have e2 : ∑ y ∈ Y₀.filter (fun y => t ∉ y.1), om (Pi.single y (f / (t - algebraMap k L c))) =
      ∑ y ∈ Y₀.filter (fun y => t ∉ y.1), ∑ j ∈ Finset.range (M y), c ^ j * om (Pi.single y (f * t⁻¹ ^ (j + 1))) := by
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.mem_filter] at hy
    exact (hM y).2 hy.2 c
  rw [e1, e2] at h0
  linear_combination h0

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
