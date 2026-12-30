import Gln.AnabelianGeometry.Foundations.Valuations.InertiaConjugacy.Statements
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.InertiaNormal

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

def IsCongruentOneAt (W : ValuationSubring A) (x : A) : Prop := W.valuation (x - 1) < 1

theorem isCongruentOneAt_val {W : ValuationSubring A} {x : A} (h : IsCongruentOneAt W x) :
    W.valuation x = 1 := by
  have e : x = 1 + (x - 1) := by ring
  rw [e, Valuation.map_one_add_of_lt _ h]

theorem isCongruentOneAt_ne {W : ValuationSubring A} {x : A} (h : IsCongruentOneAt W x) : x ≠ 0 := by
  intro h0
  have := isCongruentOneAt_val h
  rw [h0, map_zero] at this
  exact zero_ne_one this

theorem isCongruentOneAt_mul {W : ValuationSubring A} {x y : A} (hx : IsCongruentOneAt W x)
    (hy : IsCongruentOneAt W y) : IsCongruentOneAt W (x * y) := by
  unfold IsCongruentOneAt at *
  have e : x * y - 1 = (x - 1) * y + (y - 1) := by ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ hy
  rw [map_mul, isCongruentOneAt_val hy, mul_one]; exact hx

theorem isCongruentOneAt_inv {W : ValuationSubring A} {x : A} (hx : IsCongruentOneAt W x) :
    IsCongruentOneAt W x⁻¹ := by
  have h0 := isCongruentOneAt_ne hx
  unfold IsCongruentOneAt at *
  have e : x⁻¹ - 1 = -((x - 1) * x⁻¹) := by field_simp; ring
  rw [e, Valuation.map_neg, map_mul, map_inv₀, isCongruentOneAt_val hx, inv_one, mul_one]
  exact hx

theorem isCongruentOneAt_map {g : GaloisClosureAutGroup E A} {W : ValuationSubring A} (hg : FixesValuationSubring g W) {x : A}
    (hx : IsCongruentOneAt W x) : IsCongruentOneAt W (g x) := by
  unfold IsCongruentOneAt at *
  have : g x - 1 = g (x - 1) := by rw [map_sub, map_one]
  rw [this, val_lt_map hg]; exact hx

theorem isInertiaElement_one (W : ValuationSubring A) : IsInertiaElement (1 : GaloisClosureAutGroup E A) W :=
  ⟨valuationSubringImage_one W, fun a _ => by simp⟩

theorem isInertiaElement_mul {g h : GaloisClosureAutGroup E A} {W : ValuationSubring A} (hg : IsInertiaElement g W)
    (hh : IsInertiaElement h W) : IsInertiaElement (g * h) W := by
  refine ⟨?_, fun a ha => ?_⟩
  · unfold FixesValuationSubring at *; rw [← valuationSubringImage_mul, hh.1, hg.1]
  · have hb : h a ∈ W := (fixesValuationSubring_iff.mp hh.1 a).mpr ha
    have e : (g * h) a - a = (g (h a) - h a) + (h a - a) := by rw [AlgEquiv.mul_apply]; ring
    rw [e]; exact Valuation.map_add_lt _ (hg.2 _ hb) (hh.2 a ha)

end G
end PadicSections
