import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.Main

noncomputable section

namespace PadicSections
namespace G
namespace HR

open Polynomial

section Fix

variable {k₁ k₂ : Type} [Field k₁] [Field k₂] {n l : ℕ} {a : Fin n → Option k₁}
    {b : Fin n → Option k₂} (O : ValuationSubring k₁) (pt : O →+* k₂)
    (W : ValuationSubring (MarkedLineTower l a)) (r : W →+* MarkedLineTower l b)

def reducesIntoRatFunc (x : MarkedLineTower l a) : Prop :=
  ∃ hx : x ∈ W, ∃ z : RatFunc k₂, r ⟨x, hx⟩ = algebraMap (RatFunc k₂) (MarkedLineTower l b) z

variable {O pt W r}

theorem reducesIntoRatFunc_add {x y : MarkedLineTower l a} (hx : reducesIntoRatFunc W r x) (hy : reducesIntoRatFunc W r y) :
    reducesIntoRatFunc W r (x + y) := by
  obtain ⟨hx, z, hz⟩ := hx
  obtain ⟨hy, z', hz'⟩ := hy
  refine ⟨add_mem hx hy, z + z', ?_⟩
  rw [map_add, ← hz, ← hz', ← map_add]
  rfl

theorem reducesIntoRatFunc_mul {x y : MarkedLineTower l a} (hx : reducesIntoRatFunc W r x) (hy : reducesIntoRatFunc W r y) :
    reducesIntoRatFunc W r (x * y) := by
  obtain ⟨hx, z, hz⟩ := hx
  obtain ⟨hy, z', hz'⟩ := hy
  refine ⟨mul_mem hx hy, z * z', ?_⟩
  rw [map_mul, ← hz, ← hz', ← map_mul]
  rfl

theorem reducesIntoRatFunc_div (hker : ∀ x : W, r x = 0 ↔ x ∈ IsLocalRing.maximalIdeal W)
    {x y : MarkedLineTower l a} (hx : reducesIntoRatFunc W r x) (hy : reducesIntoRatFunc W r y)
    (hy0 : ∀ hy' : y ∈ W, r ⟨y, hy'⟩ ≠ 0) : reducesIntoRatFunc W r (x / y) := by
  obtain ⟨hx, z, hz⟩ := hx
  obtain ⟨hy, z', hz'⟩ := hy
  have hu : IsUnit (⟨y, hy⟩ : W) := by
    by_contra h
    exact hy0 hy ((hker _).2 ((IsLocalRing.mem_maximalIdeal _).2 h))
  have hyne : y ≠ 0 := by
    intro h0; apply hy0 hy; subst h0; exact map_zero r
  have hinv : y⁻¹ ∈ W := by
    obtain ⟨u, hu'⟩ := hu
    have : ((u⁻¹ : Wˣ) : W) * (⟨y, hy⟩ : W) = 1 := by rw [← hu']; exact u.inv_mul
    have h2 : ((((u⁻¹ : Wˣ) : W) : MarkedLineTower l a)) * y = 1 := by
      have := congrArg Subtype.val this; simpa using this
    rw [inv_eq_of_mul_eq_one_left h2]; exact (((u⁻¹ : Wˣ) : W)).2
  have hdiv : x / y ∈ W := by rw [div_eq_mul_inv]; exact mul_mem hx hinv
  refine ⟨hdiv, z / z', ?_⟩
  have hm : (⟨x / y, hdiv⟩ : W) * ⟨y, hy⟩ = ⟨x, hx⟩ := by
    apply Subtype.ext; simp [div_mul_cancel₀ x hyne]
  have hz'0 : z' ≠ 0 := by
    intro h0; apply hy0 hy; rw [hz', h0, map_zero]
  have e := congrArg r hm
  rw [map_mul, hz, hz'] at e
  rw [map_div₀, ← e, mul_div_cancel_right₀]
  rw [Ne, map_eq_zero]; exact hz'0

end Fix

section Poly

variable {k₁ k₂ : Type} [Field k₁] [Field k₂] {n l : ℕ} {a : Fin n → Option k₁}
    {b : Fin n → Option k₂} {O : ValuationSubring k₁} {pt : O →+* k₂}
    {W : ValuationSubring (MarkedLineTower l a)} {r : W →+* MarkedLineTower l b}

def reducesTo₂ (W : ValuationSubring (MarkedLineTower l a)) (r : W →+* MarkedLineTower l b) (x : MarkedLineTower l a) (v : MarkedLineTower l b) : Prop :=
  ∃ hx : x ∈ W, r ⟨x, hx⟩ = v

theorem reducesTo_add {x y : MarkedLineTower l a} {v w : MarkedLineTower l b} (hx : reducesTo₂ W r x v)
    (hy : reducesTo₂ W r y w) : reducesTo₂ W r (x + y) (v + w) := by
  obtain ⟨hx, e⟩ := hx; obtain ⟨hy, e'⟩ := hy
  exact ⟨add_mem hx hy, by rw [← e, ← e', ← map_add]; rfl⟩

theorem reducesTo_mul {x y : MarkedLineTower l a} {v w : MarkedLineTower l b} (hx : reducesTo₂ W r x v)
    (hy : reducesTo₂ W r y w) : reducesTo₂ W r (x * y) (v * w) := by
  obtain ⟨hx, e⟩ := hx; obtain ⟨hy, e'⟩ := hy
  exact ⟨mul_mem hx hy, by rw [← e, ← e', ← map_mul]; rfl⟩

theorem reducesTo_pow {x : MarkedLineTower l a} {v : MarkedLineTower l b} (hx : reducesTo₂ W r x v) (m : ℕ) :
    reducesTo₂ W r (x ^ m) (v ^ m) := by
  obtain ⟨hx, e⟩ := hx
  exact ⟨pow_mem hx m, by rw [← e, ← map_pow]; rfl⟩

theorem reduction_algebraMap_polynomial_map
    (ht : ∃ h : tM l a ∈ W, r ⟨_, h⟩ = tM l b)
    (hc : ∀ (x : k₁) (h : x ∈ O) (h' : cM l a x ∈ W), r ⟨_, h'⟩ = cM l b (pt ⟨x, h⟩))
    (hcW : ∀ x : k₁, cM l a x ∈ W ↔ x ∈ O) (f : Polynomial O) :
    reducesTo₂ W r
      (algebraMap (RatFunc k₁) (MarkedLineTower l a) (algebraMap (Polynomial k₁) (RatFunc k₁) (f.map (algebraMap O k₁))))
      (algebraMap (RatFunc k₂) (MarkedLineTower l b) (algebraMap (Polynomial k₂) (RatFunc k₂) (f.map pt))) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, map_add]
    exact reducesTo_add hp hq
  | monomial m c =>
    have hQc : reducesTo₂ W r (cM l a (c : k₁)) (cM l b (pt c)) :=
      ⟨(hcW _).2 c.2, hc _ c.2 _⟩
    obtain ⟨htW, htr⟩ := ht
    have hQt : reducesTo₂ W r (tM l a) (tM l b) := ⟨htW, htr⟩
    have h := reducesTo_mul hQc (reducesTo_pow hQt m)
    have e1 : algebraMap (RatFunc k₁) (MarkedLineTower l a) (algebraMap (Polynomial k₁) (RatFunc k₁)
        ((Polynomial.monomial m c).map (algebraMap O k₁))) = cM l a (c : k₁) * tM l a ^ m := by
      rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
      simp [cM, tM, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    have e2 : algebraMap (RatFunc k₂) (MarkedLineTower l b) (algebraMap (Polynomial k₂) (RatFunc k₂)
        ((Polynomial.monomial m c).map pt)) = cM l b (pt c) * tM l b ^ m := by
      rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
      simp [cM, tM, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [e1, e2]; exact h

end Poly

end HR
end G
end PadicSections
