import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Valuations.ExtensionsOfValuationRings.IntegralDenominator

noncomputable section
namespace PadicSections
namespace G
namespace IntegralClosureCenter

open IntegralClosureFractions

variable {F F' : Type} [Field F] [Field F'] [Algebra F F'] (V : ValuationSubring F)

theorem int_mem (W : ValuationSubring F') (hW : W.comap (algebraMap F F') = V) {b : F'}
    (hb : IsIntegral V b) : b ∈ W := by
  let f : V →+* W := (algebraMap F F').restrict V W (fun x hx => by rw [← hW] at hx; exact hx)
  have hcomp : (algebraMap W F').comp f = algebraMap V F' := by
    ext a; rw [IsScalarTower.algebraMap_apply V F F']; rfl
  obtain ⟨p, hpm, hp⟩ := hb
  have : IsIntegral W b := ⟨p.map f, hpm.map f, by rw [Polynomial.eval₂_map, hcomp]; exact hp⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := W) (K := F')).1 this
  rw [← hy]; exact y.2

theorem isInt (b : integralClosure V F') : IsIntegral V (b : F') :=
  (mem_integralClosure_iff _ _).1 b.2

theorem int_le (W : ValuationSubring F') (hW : W.comap (algebraMap F F') = V) {b : F'}
    (hb : IsIntegral V b) : W.valuation b ≤ 1 :=
  (W.valuation_le_one_iff _).2 (int_mem V W hW hb)

theorem lt_one_iff (W : ValuationSubring F') (y : F') :
    W.valuation y < 1 ↔ y = 0 ∨ y⁻¹ ∉ W := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  simp only [hy, false_or]
  rw [← ValuationSubring.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hy),
    inv_inv]

def cen (W : ValuationSubring F') (hW : W.comap (algebraMap F F') = V) :
    Ideal (integralClosure V F') where
  carrier := {b | W.valuation (b : F') < 1}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, Subalgebra.coe_add] at *
    exact lt_of_le_of_lt (W.valuation.map_add _ _) (max_lt ha hb)
  smul_mem' := fun c b hb => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, map_mul] at *
    rw [mul_comm]; exact mul_lt_one_of_lt_of_le hb (int_le V W hW (isInt V c))

theorem mem_cen (W : ValuationSubring F') (hW : W.comap (algebraMap F F') = V)
    (b : integralClosure V F') : b ∈ cen V W hW ↔ W.valuation (b : F') < 1 := Iff.rfl

instance cen_prime (W : ValuationSubring F') (hW : W.comap (algebraMap F F') = V) :
    (cen V W hW).IsPrime where
  ne_top' := fun h => by
    have : (1 : integralClosure V F') ∈ cen V W hW := h ▸ Submodule.mem_top
    rw [mem_cen] at this; simp at this
  mem_or_mem' := fun {a b} hab => by
    by_contra hc
    push Not at hc
    rw [mem_cen, mem_cen] at hc
    rw [mem_cen, Subalgebra.coe_mul, map_mul] at hab
    have ha := le_antisymm (int_le V W hW (isInt V a)) (not_lt.1 hc.1)
    have hb := le_antisymm (int_le V W hW (isInt V b)) (not_lt.1 hc.2)
    rw [ha, hb, one_mul] at hab
    exact lt_irrefl _ hab

theorem cen_comap (W : ValuationSubring F') (hW : W.comap (algebraMap F F') = V) :
    Ideal.comap (algebraMap V (integralClosure V F')) (cen V W hW) = IsLocalRing.maximalIdeal V := by
  ext a
  rw [Ideal.mem_comap, mem_cen, ValuationSubring.valuation_lt_one_iff]
  have : ((algebraMap V (integralClosure V F') a : integralClosure V F') : F') =
      algebraMap F F' (a : F) := by
    rfl
  rw [this, cmp_lt V W hW]

theorem cen_max (W : ValuationSubring F') (hW : W.comap (algebraMap F F') = V) :
    (cen V W hW).IsMaximal :=
  CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _
    (by rw [cen_comap]; exact IsLocalRing.maximalIdeal.isMaximal _)

end IntegralClosureCenter
end G
end PadicSections
