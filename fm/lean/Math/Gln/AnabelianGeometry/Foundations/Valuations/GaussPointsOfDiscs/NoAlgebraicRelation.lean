import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPointsOfDiscs.GaussNorm
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

namespace GaussNormIndependence
open GaussValuationMembership
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem contra {u z : F} {V : ValuationSubring F} (hu : LiesOverGaussPoint₂ b u V) (hz0 : z ≠ 0) (n : ℕ) (c : ℕ → F)
    (hsum : ∑ k ∈ Finset.range (n + 1), c k * u ^ k = 0) (hne : c n ≠ 0) (lam : ℕ → Ω) (m : ℕ → ℕ) (w : ℕ → F)
    (hrep : ∀ k, c k ≠ 0 → c k = algebraMap Ω F (lam k) * z ^ (m k) * w k ∧ V.valuation (w k - 1) < 1 ∧ lam k ≠ 0)
    (hind : ∀ k k', c k ≠ 0 → c k' ≠ 0 → V.valuation (algebraMap Ω F (lam k) * z ^ (m k)) =
      V.valuation (algebraMap Ω F (lam k') * z ^ (m k')) → m k = m k') : False := by
  set S := (Finset.range (n + 1)).filter (fun k => c k ≠ 0) with hSdef
  have hS : S.Nonempty := ⟨n, Finset.mem_filter.2 ⟨Finset.self_mem_range_succ n, hne⟩⟩
  obtain ⟨k0, hk0, hmax⟩ := S.exists_max_image (fun k => V.valuation (algebraMap Ω F (lam k) * z ^ (m k))) hS
  have hc0 : c k0 ≠ 0 := (Finset.mem_filter.1 hk0).2
  obtain ⟨-, -, hl0⟩ := hrep k0 hc0
  have hv1 : V.valuation u = 1 := val1 hu
  have hw1 : ∀ k, c k ≠ 0 → V.valuation (w k) = 1 := by
    intro k hk
    have := Valuation.map_eq_of_sub_lt V.valuation (x := 1) (y := w k) (by rw [map_one]; exact (hrep k hk).2.1)
    rwa [map_one] at this
  set D := algebraMap Ω F (lam k0) * z ^ (m k0) with hD
  have hD0 : D ≠ 0 := mul_ne_zero ((_root_.map_ne_zero _).2 hl0) (pow_ne_zero _ hz0)
  have hvD0 : V.valuation D ≠ 0 := (Valuation.ne_zero_iff _).2 hD0
  set T := S.filter (fun k => V.valuation (algebraMap Ω F (lam k) * z ^ (m k)) = V.valuation D) with hTdef
  set R := S.filter (fun k => ¬ V.valuation (algebraMap Ω F (lam k) * z ^ (m k)) = V.valuation D) with hRdef
  have hT : T.Nonempty := ⟨k0, Finset.mem_filter.2 ⟨hk0, rfl⟩⟩
  have hsumS : ∑ k ∈ S, c k * u ^ k = 0 := by
    rw [Finset.sum_filter_of_ne (fun k _ h => left_ne_zero_of_mul h)]; exact hsum
  have hsplit : ∑ k ∈ S, c k * u ^ k = ∑ k ∈ T, c k * u ^ k + ∑ k ∈ R, c k * u ^ k :=
    (Finset.sum_filter_add_sum_filter_not S _ _).symm
  have hmT : ∀ k ∈ T, m k = m k0 := fun k hk =>
    hind k k0 (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).2 hc0 (Finset.mem_filter.1 hk).2
  have hεv : ∀ k ∈ T, V.valuation (algebraMap Ω F (lam k / lam k0)) = 1 := by
    intro k hk
    have h := (Finset.mem_filter.1 hk).2
    rw [hmT k hk, map_mul, hD, map_mul] at h
    have hz : V.valuation (z ^ m k0) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hz0)
    have h' := mul_right_cancel₀ hz h
    rw [map_div₀, map_div₀, h', div_self ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hl0))]
  have hA : ∑ k ∈ T, c k * u ^ k = D * (∑ k ∈ T, algebraMap Ω F (lam k / lam k0) * u ^ k) +
      D * (∑ k ∈ T, algebraMap Ω F (lam k / lam k0) * (w k - 1) * u ^ k) := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hck := (hrep k (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).2).1
    rw [hck, hmT k hk, hD, map_div₀]
    have hL : algebraMap Ω F (lam k0) ≠ 0 := (_root_.map_ne_zero _).2 hl0
    field_simp
    ring
  have hmain : ∑ k ∈ T, algebraMap Ω F (lam k / lam k0) * u ^ k =
      -(∑ k ∈ T, algebraMap Ω F (lam k / lam k0) * (w k - 1) * u ^ k + (∑ k ∈ R, c k * u ^ k) / D) := by
    have h0 := hsumS
    rw [hsplit, hA] at h0
    field_simp
    linear_combination h0
  have hG := gnorm hu T hT (fun k => lam k / lam k0) (fun k hk => (v1_const hu.1 (hεv k hk)).1)
    (fun k hk => (v1_const hu.1 (hεv k hk)).2.1) (fun k hk => (v1_const hu.1 (hεv k hk)).2.2)
  rw [hmain, Valuation.map_neg] at hG
  have hB : V.valuation (∑ k ∈ T, algebraMap Ω F (lam k / lam k0) * (w k - 1) * u ^ k) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun k hk => ?_
    rw [map_mul, map_mul, hεv k hk, one_mul, map_pow, hv1, one_pow, mul_one]
    exact (hrep k (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).2).2.1
  have hC : V.valuation ((∑ k ∈ R, c k * u ^ k) / D) < 1 := by
    rw [Finset.sum_div]
    refine Valuation.map_sum_lt _ one_ne_zero fun k hk => ?_
    have hkS := (Finset.mem_filter.1 hk).1
    have hck0 := (Finset.mem_filter.1 hkS).2
    have hne' := (Finset.mem_filter.1 hk).2
    have hle := hmax k hkS
    have hck := (hrep k hck0).1
    have e : c k * u ^ k / D = (algebraMap Ω F (lam k) * z ^ m k) * (w k * u ^ k) / D := by rw [hck]; ring
    have hlt : V.valuation (algebraMap Ω F (lam k) * z ^ m k) < V.valuation D := lt_of_le_of_ne hle hne'
    rw [e, map_div₀, map_mul (x := algebraMap Ω F (lam k) * z ^ m k), map_mul (x := w k), hw1 k hck0, map_pow, hv1,
      one_pow, mul_one, mul_one, div_lt_one₀ (zero_lt_iff.2 hvD0)]
    exact hlt
  have := lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hB hC)
  rw [hG] at this
  exact lt_irrefl _ this

end GaussNormIndependence
end PadicSections.G.LocalCurveModels
