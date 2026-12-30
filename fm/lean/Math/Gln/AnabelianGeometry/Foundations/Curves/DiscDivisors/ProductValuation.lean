import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.DiscPlacesInjective
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q.DeL
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem prod_zpow_eq_zpow_sum_of_ne_zero₃ {G ι : Type} [CommGroupWithZero G] (a : G) (ha : a ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ha]

variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r : ℕ} {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}

theorem valuation_discParameter_sub_const (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) {z : Ω} (hz : ‖b.j z‖ < 1) (z₁ : Ω) :
    (X.Q j z).1.valuation (X.ta j - algebraMap Ω F z₁) = (X.Q j z).1.valuation (X.ta j - algebraMap Ω F z) ^ (if z₁ = z then (1 : ℤ) else 0) := by
  split_ifs with h
  · rw [h, zpow_one]
  · rw [zpow_zero]
    have hv : Val (X.Q j z) (X.ta j) z := (((X.pt j z hz).1 (X.Q j z)).1 rfl).2
    have hs : z - z₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have e : X.ta j - algebraMap Ω F z₁ = (X.ta j - algebraMap Ω F z) + algebraMap Ω F (z - z₁) := by rw [map_sub]; ring
    have h1 := place_valuation_algebraMap (X.Q j z) hs
    have h2 : (X.Q j z).1.valuation (X.ta j - algebraMap Ω F z) < (X.Q j z).1.valuation (algebraMap Ω F (z - z₁)) := by
      rw [h1]; exact hv
    rw [e, Valuation.map_add_eq_of_lt_right _ h2, h1]

theorem valuation_discParameter (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) {z : Ω} (hz : ‖b.j z‖ < 1) :
    (X.Q j z).1.valuation (X.ta j) = (X.Q j z).1.valuation (X.ta j - algebraMap Ω F z) ^ (if z = 0 then (1 : ℤ) else 0) := by
  have := valuation_discParameter_sub_const X j hz 0
  rw [map_zero, sub_zero] at this
  rw [this]; congr 1
  exact if_congr eq_comm rfl rfl

theorem valuation_mul_inv_prod_factors (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) {N : ℕ} (zs : Fin N → Ω) (s : F) (E : HDiv Ω F) (hE : IsPrincipalDivisorOf s E) (e : ℤ)
    {z : Ω} (hz : ‖b.j z‖ < 1) :
    (X.Q j z).1.valuation (s * X.ta j ^ e * (∏ i, (X.ta j - algebraMap Ω F (zs i)) * (X.ta j)⁻¹)⁻¹) =
      (X.Q j z).1.valuation (X.ta j - algebraMap Ω F z) ^
        (E (X.Q j z) + e * (if z = 0 then 1 else 0) - ∑ i, ((if zs i = z then 1 else 0) - (if z = 0 then 1 else 0))) := by
  have hu := (X.pt j z hz).2.1
  set π := X.ta j - algebraMap Ω F z
  have hne : (X.Q j z).1.valuation π ≠ 0 := ne_of_gt (isUnif_valuation_pos _ hu)
  have hs := hE.2 (X.Q j z) π hu
  rw [map_mul, map_mul, map_zpow₀, map_inv₀, map_prod, hs, valuation_discParameter X j hz]
  have hp : ∏ i, (X.Q j z).1.valuation ((X.ta j - algebraMap Ω F (zs i)) * (X.ta j)⁻¹) =
      (X.Q j z).1.valuation π ^ ∑ i, ((if zs i = z then (1 : ℤ) else 0) - (if z = 0 then 1 else 0)) := by
    rw [← prod_zpow_eq_zpow_sum_of_ne_zero₃ _ hne]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_mul, map_inv₀, valuation_discParameter_sub_const X j hz, valuation_discParameter X j hz, ← zpow_neg, ← zpow_add₀ hne, sub_eq_add_neg]
  rw [hp, ← zpow_mul, ← zpow_neg, ← zpow_add₀ hne, ← zpow_add₀ hne]
  congr 1; ring

theorem mul_inv_prod_factors_mem_place_iff (X : ModelInDiscsAtInfinity M τ C) (j : Fin (r + 1)) {N : ℕ} (zs : Fin N → Ω) (s : F) (E : HDiv Ω F) (hE : IsPrincipalDivisorOf s E) (e : ℤ)
    {z : Ω} (hz : ‖b.j z‖ < 1) :
    s * X.ta j ^ e * (∏ i, (X.ta j - algebraMap Ω F (zs i)) * (X.ta j)⁻¹)⁻¹ ∈ (X.Q j z).1 ↔
      0 ≤ E (X.Q j z) + e * (if z = 0 then 1 else 0) - ∑ i, ((if zs i = z then 1 else 0) - (if z = 0 then 1 else 0)) := by
  have hu := (X.pt j z hz).2.1
  rw [← (X.Q j z).1.valuation_le_one_iff, valuation_mul_inv_prod_factors X j zs s E hE e hz]
  exact zpow_le_one_iff_right_of_lt_one₀ (isUnif_valuation_pos _ hu) hu.1

end PadicSections.G.LocalCurveModels.Q.DeL
