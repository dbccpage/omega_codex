import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.OrderAtPlace
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.HondaTateConverse.OrderAndResidue
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.PrincipalDegreeZero

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem pi_ap (pi : B.HPlace ka K → Kˣ) (E : B.HDiv ka K) (v : B.HPlace ka K) :
    ((piE pi E : Ide ka K) : B.HPlace ka K → Kˣ) v = pi v ^ E v := rfl

theorem idele_order_eq_zero_of_valuation_eq_one (hF : B.IsFunField ka K) {pi : B.HPlace ka K → Kˣ}
    (hpi : ∀ V, B.IsUnif V (pi V : K)) (v : B.HPlace ka K) {a : Kˣ}
    (ha : v.1.valuation (a : K) = 1) : PlaceOrderResidue.placeOrder₄ hF v a = 0 :=
  PlaceOrderResidue.placeOrder_eq_of_valuation_eq hF v a (hpi v) 0 (by rw [ha, zpow_zero])

def ideleDivisor (hF : B.IsFunField ka K) (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K))
    (x : Ide ka K) : B.HDiv ka K :=
  Finsupp.ofSupportFinite (fun v => PlaceOrderResidue.placeOrder₄ hF v ((x : B.HPlace ka K → Kˣ) v))
    (Set.Finite.subset (x.2 : {w : B.HPlace ka K | w.1.valuation ((x : B.HPlace ka K → Kˣ) w : K) ≠ 1}.Finite)
      fun v hv h1 => hv (idele_order_eq_zero_of_valuation_eq_one hF hpi v h1))

variable {hF : B.IsFunField ka K} {pi : B.HPlace ka K → Kˣ} {hpi : ∀ V, B.IsUnif V (pi V : K)}

theorem ideleDivisor_ap (x : Ide ka K) (v : B.HPlace ka K) :
    ideleDivisor hF pi hpi x v = PlaceOrderResidue.placeOrder₄ hF v ((x : B.HPlace ka K → Kˣ) v) := rfl

theorem ideleDivisor_mul₄ (x y : Ide ka K) :
    ideleDivisor hF pi hpi (x * y) = ideleDivisor hF pi hpi x + ideleDivisor hF pi hpi y := by
  ext v
  rw [Finsupp.add_apply, ideleDivisor_ap, ideleDivisor_ap, ideleDivisor_ap]
  exact PlaceOrderResidue.placeOrder_mul hF v _ _ (hpi v)

theorem ideleDivisor_allU {x : Ide ka K} (hx : IsUnitAtAllPlaces x) : ideleDivisor hF pi hpi x = 0 := by
  ext v
  rw [ideleDivisor_ap, Finsupp.coe_zero, Pi.zero_apply]
  exact idele_order_eq_zero_of_valuation_eq_one hF hpi v (hx v)

theorem divisor_deg_add₅ (D E : B.HDiv ka K) : (D + E).deg = D.deg + E.deg :=
  (B.degHom ka K).map_add D E

theorem divisor_deg_zero₃ : (0 : B.HDiv ka K).deg = 0 :=
  (B.degHom ka K).map_zero

theorem divisor_deg_single_one₂ (x : B.HPlace ka K) : B.HDiv.deg (Finsupp.single x (1 : ℤ)) = x.deg := by
  unfold B.HDiv.deg
  rw [Finsupp.sum_single_index (by simp), one_mul]

theorem ideleDivisor_pi (x : B.HPlace ka K) :
    ideleDivisor hF pi hpi (piE pi (Finsupp.single x 1)) = Finsupp.single x 1 := by
  ext v
  rw [ideleDivisor_ap, pi_ap]
  by_cases h : v = x
  · subst h
    rw [Finsupp.single_eq_same]
    exact PlaceOrderResidue.placeOrder_eq_of_valuation_eq hF v _ (hpi v) 1 (by rw [zpow_one, zpow_one])
  · rw [Finsupp.single_eq_of_ne h, zpow_zero]
    exact idele_order_eq_zero_of_valuation_eq_one hF hpi v (by simp)

theorem ideleDivisor_cst {x : Ide ka K} {a : Kˣ} (hx : ∀ v, (x : B.HPlace ka K → Kˣ) v = a) :
    (ideleDivisor hF pi hpi x).deg = 0 := by
  refine PrincipalDivisorDegreeZero₃.deg_zero hF (a : K) _ a.ne_zero fun V t ht => ?_
  rw [ideleDivisor_ap, hx V]
  exact PlaceOrderResidue.valuation_eq_zpow_placeOrder hF V a ht

def ideleDegreeChar {R : Type} [CommMonoid R] (hF : B.IsFunField ka K) (pi : B.HPlace ka K → Kˣ)
    (hpi : ∀ V, B.IsUnif V (pi V : K)) (c : Rˣ) : Ide ka K →* Rˣ where
  toFun x := c ^ (-(ideleDivisor hF pi hpi x).deg)
  map_one' := by
    have : ideleDivisor hF pi hpi (1 : Ide ka K) = 0 := ideleDivisor_allU fun v => by
      show v.1.valuation (((1 : B.HPlace ka K → Kˣ) v : Kˣ) : K) = 1
      simp
    rw [this, divisor_deg_zero₃, neg_zero, zpow_zero]
  map_mul' x y := by
    rw [ideleDivisor_mul₄, divisor_deg_add₅, neg_add, zpow_add]

theorem ideleDegreeChar_ap {R : Type} [CommMonoid R] (c : Rˣ) (x : Ide ka K) :
    ideleDegreeChar hF pi hpi c x = c ^ (-(ideleDivisor hF pi hpi x).deg) := rfl

theorem ideleDegreeChar_pi {R : Type} [CommMonoid R] (c : Rˣ) (x : B.HPlace ka K) :
    ideleDegreeChar hF pi hpi c (piE pi (Finsupp.single x 1)) = c ^ (-(x.deg : ℤ)) := by
  rw [ideleDegreeChar_ap, ideleDivisor_pi, divisor_deg_single_one₂]

theorem ideleDegreeChar_allU {R : Type} [CommMonoid R] (c : Rˣ) {x : Ide ka K} (hx : IsUnitAtAllPlaces x) :
    ideleDegreeChar hF pi hpi c x = 1 := by
  rw [ideleDegreeChar_ap, ideleDivisor_allU hx, divisor_deg_zero₃, neg_zero, zpow_zero]

theorem ideleDegreeChar_cst {R : Type} [CommMonoid R] (c : Rˣ) {x : Ide ka K} {a : Kˣ}
    (hx : ∀ v, (x : B.HPlace ka K → Kˣ) v = a) : ideleDegreeChar hF pi hpi c x = 1 := by
  rw [ideleDegreeChar_ap, ideleDivisor_cst hx, neg_zero, zpow_zero]

theorem ideleDegreeChar_pow {R : Type} [CommMonoid R] (c : Rˣ) {f : ℕ} (hc : c ^ f = 1) (x : Ide ka K) :
    ideleDegreeChar hF pi hpi c x ^ f = 1 := by
  rw [ideleDegreeChar_ap, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hc, one_zpow]

theorem local_idele_eq_uniformizer_pow_mul_unit (hF : B.IsFunField ka K) (hpi : ∀ V, B.IsUnif V (pi V : K)) (x0 : B.HPlace ka K) (x : Ide ka K)
    (hx : ∀ w, w ≠ x0 → (x : B.HPlace ka K → Kˣ) w = 1) :
    ∃ k : ℤ, ∃ u : Ide ka K, IsUnitAtAllPlaces u ∧ (∀ w, w ≠ x0 → (u : B.HPlace ka K → Kˣ) w = 1) ∧
      x = piE pi (Finsupp.single x0 1) ^ k * u := by
  set k := PlaceOrderResidue.placeOrder₄ hF x0 ((x : B.HPlace ka K → Kˣ) x0)
  refine ⟨k, (piE pi (Finsupp.single x0 1)) ^ (-k) * x, fun w => ?_, fun w hw => ?_, ?_⟩
  · show w.1.valuation (((pi w ^ (Finsupp.single x0 (1 : ℤ) w)) ^ (-k) * (x : B.HPlace ka K → Kˣ) w : Kˣ) : K) = 1
    by_cases h : w = x0
    · subst h
      rw [Finsupp.single_eq_same, zpow_one, Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀,
        PlaceOrderResidue.valuation_eq_zpow_placeOrder hF w ((x : B.HPlace ka K → Kˣ) w) (hpi w), ← zpow_add₀ (B.Voc_unif_ne_zero w (hpi w)), neg_add_cancel, zpow_zero]
    · rw [Finsupp.single_eq_of_ne h, zpow_zero, one_zpow, one_mul, hx w h]
      simp
  · show (pi w ^ (Finsupp.single x0 (1 : ℤ) w)) ^ (-k) * (x : B.HPlace ka K → Kˣ) w = 1
    rw [Finsupp.single_eq_of_ne hw, zpow_zero, one_zpow, one_mul, hx w hw]
  · rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
