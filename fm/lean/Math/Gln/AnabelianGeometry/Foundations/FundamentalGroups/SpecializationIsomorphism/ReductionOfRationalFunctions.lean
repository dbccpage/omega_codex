import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationIsomorphism.ReductionOfPolynomials

noncomputable section

namespace PadicSections
namespace G
namespace HR

open Polynomial

variable {k₁ k₂ : Type} [Field k₁] [Field k₂] {n l : ℕ} {a : Fin n → Option k₁}
    {b : Fin n → Option k₂} {O : ValuationSubring k₁} {pt : O →+* k₂}
    {W : ValuationSubring (MarkedLineTower l a)} {r : W →+* MarkedLineTower l b}

theorem map_ne_zero_of_reduction_ne_zero (g : Polynomial O) (hg : polyResidueReduction O g ≠ 0) : g.map pt ≠ 0 := by
  intro h0
  apply hg
  ext i
  simp only [polyResidueReduction, Polynomial.coeff_map, Polynomial.coeff_zero]
  by_contra hne
  have hu : IsUnit (g.coeff i) := by
    by_contra h
    exact hne ((IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 h))
  have := congrArg (fun q => q.coeff i) h0
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at this
  exact (hu.map pt).ne_zero this

theorem reducesIntoRatFunc_of_mem_gaussFractionSet
    (ht : ∃ h : tM l a ∈ W, r ⟨_, h⟩ = tM l b)
    (hc : ∀ (x : k₁) (h : x ∈ O) (h' : cM l a x ∈ W), r ⟨_, h'⟩ = cM l b (pt ⟨x, h⟩))
    (hcW : ∀ x : k₁, cM l a x ∈ W ↔ x ∈ O)
    (hker : ∀ x : W, r x = 0 ↔ x ∈ IsLocalRing.maximalIdeal W)
    (u : RatFunc k₁) (hu : u ∈ gaussFractionSet O) :
    reducesIntoRatFunc W r (algebraMap (RatFunc k₁) (MarkedLineTower l a) u) := by
  obtain ⟨f, g, hg, rfl⟩ := hu
  have hf := reduction_algebraMap_polynomial_map (pt := pt) ht hc hcW f
  have hg' := reduction_algebraMap_polynomial_map (pt := pt) ht hc hcW g
  rw [polyEmbedRatFunc, polyEmbedRatFunc, map_div₀]
  apply reducesIntoRatFunc_div hker ⟨hf.1, _, hf.2⟩ ⟨hg'.1, _, hg'.2⟩
  intro hy
  rw [show (⟨_, hy⟩ : W) = ⟨_, hg'.1⟩ from rfl, hg'.2]
  rw [Ne, map_eq_zero]
  intro h0
  exact map_ne_zero_of_reduction_ne_zero (pt := pt) g hg
    ((injective_iff_map_eq_zero _).1 (RatFunc.algebraMap_injective k₂) _ h0)

theorem exists_reduction_eq_algebraMap_ratFunc
    (ht : ∃ h : tM l a ∈ W, r ⟨_, h⟩ = tM l b)
    (hc : ∀ (x : k₁) (h : x ∈ O) (h' : cM l a x ∈ W), r ⟨_, h'⟩ = cM l b (pt ⟨x, h⟩))
    (hcW : ∀ x : k₁, cM l a x ∈ W ↔ x ∈ O)
    (hker : ∀ x : W, r x = 0 ↔ x ∈ IsLocalRing.maximalIdeal W)
    (y : RatFunc k₁) (hy : algebraMap (RatFunc k₁) (MarkedLineTower l a) y ∈ W) :
    ∃ z : RatFunc k₂, r ⟨_, hy⟩ = algebraMap (RatFunc k₂) (MarkedLineTower l b) z := by
  by_cases hy0 : y = 0
  · subst hy0
    refine ⟨0, ?_⟩
    have h0 : (⟨_, hy⟩ : W) = 0 := Subtype.ext (map_zero _)
    rw [h0, map_zero, map_zero]
  obtain ⟨G, hG, -, -, hunit, -⟩ := gaussSetIsValuationRing_holds O
  obtain ⟨c, u, hcu⟩ := hunit y hy0
  have hu1 : G.valuation ((u : (RatFunc k₁)ˣ) : RatFunc k₁) = 1 := (G.mem_unitGroup_iff _).1 u.2
  have huG : ((u : (RatFunc k₁)ˣ) : RatFunc k₁) ∈ gaussFractionSet O := by
    rw [← hG]; exact (G.valuation_le_one_iff _).1 hu1.le
  have huG' : ((u : (RatFunc k₁)ˣ) : RatFunc k₁)⁻¹ ∈ gaussFractionSet O := by
    rw [← hG]; apply (G.valuation_le_one_iff _).1; rw [map_inv₀, hu1, inv_one]
  have hPu := reducesIntoRatFunc_of_mem_gaussFractionSet ht hc hcW hker _ huG
  have hPu' := reducesIntoRatFunc_of_mem_gaussFractionSet ht hc hcW hker _ huG'
  have hune : ((u : (RatFunc k₁)ˣ) : RatFunc k₁) ≠ 0 := Units.ne_zero _
  have hcy : algebraMap k₁ (RatFunc k₁) c = y * ((u : (RatFunc k₁)ˣ) : RatFunc k₁)⁻¹ := by
    rw [hcu, mul_assoc, mul_inv_cancel₀ hune, mul_one]
  have hcW' : cM l a c ∈ W := by
    have : cM l a c = algebraMap (RatFunc k₁) (MarkedLineTower l a) y *
        algebraMap (RatFunc k₁) (MarkedLineTower l a) (((u : (RatFunc k₁)ˣ) : RatFunc k₁)⁻¹) := by
      rw [← map_mul, ← hcy]; rfl
    rw [this]; exact mul_mem hy hPu'.1
  have hcO : c ∈ O := (hcW c).1 hcW'
  have hPc : reducesIntoRatFunc W r (cM l a c) :=
    ⟨hcW', algebraMap k₂ (RatFunc k₂) (pt ⟨c, hcO⟩), by rw [hc c hcO hcW']; rfl⟩
  have hP := reducesIntoRatFunc_mul hPc hPu
  have e : cM l a c * algebraMap (RatFunc k₁) (MarkedLineTower l a) ((u : (RatFunc k₁)ˣ) : RatFunc k₁) =
      algebraMap (RatFunc k₁) (MarkedLineTower l a) y := by
    rw [hcu, map_mul]; rfl
  rw [e] at hP
  obtain ⟨_, z, hz⟩ := hP
  exact ⟨z, hz⟩

end HR
end G
end PadicSections
