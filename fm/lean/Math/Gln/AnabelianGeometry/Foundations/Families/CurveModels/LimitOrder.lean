import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.BoundedDegreeField
import Gln.AnabelianGeometry.Foundations.Families.CurveModels.ValuationOrder

noncomputable section

namespace PadicSections
namespace G
namespace LimitValuationOrder

open ValuationOrderComparison UltralimitFunctionField

variable {U : Ultrafilter ℕ} {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

theorem mk_eq_iff (w w' : ∀ i, L i) : UltralimitFunctionField.mk U w = UltralimitFunctionField.mk U w' ↔ ∀ᶠ i in (U : Filter ℕ), w i = w' i := by
  rw [Ideal.Quotient.eq]
  change (∀ᶠ i in (U : Filter ℕ), (w - w') i = 0) ↔ _
  simp [sub_eq_zero]

theorem mk_eq_zero_iff (w : ∀ i, L i) : UltralimitFunctionField.mk U w = 0 ↔ ∀ᶠ i in (U : Filter ℕ), w i = 0 := by
  rw [show (0 : UP U L) = UltralimitFunctionField.mk U 0 from rfl, mk_eq_iff]; rfl

theorem mk_mul (w w' : ∀ i, L i) : UltralimitFunctionField.mk U (fun i => w i * w' i) = UltralimitFunctionField.mk U w * UltralimitFunctionField.mk U w' :=
  map_mul (Ideal.Quotient.mk _) w w'

theorem mk_inv (w : ∀ i, L i) : UltralimitFunctionField.mk U (fun i => (w i)⁻¹) = (UltralimitFunctionField.mk U w)⁻¹ := by
  by_cases h : ∀ᶠ i in (U : Filter ℕ), w i = 0
  · rw [(mk_eq_zero_iff w).2 h, inv_zero, mk_eq_zero_iff]
    filter_upwards [h] with i hi
    simp [hi]
  · have h' : ∀ᶠ i in (U : Filter ℕ), w i ≠ 0 := Ultrafilter.eventually_not.2 h
    symm
    apply inv_eq_of_mul_eq_one_right
    rw [← mk_mul, show (1 : UP U L) = UltralimitFunctionField.mk U 1 from rfl, mk_eq_iff]
    filter_upwards [h'] with i hi
    simp [hi]

theorem mk_zpow (w : ∀ i, L i) (e : ℤ) : UltralimitFunctionField.mk U (fun i => w i ^ e) = UltralimitFunctionField.mk U w ^ e := by
  rcases e with n | n
  · simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact map_pow (Ideal.Quotient.mk _) w n
  · simp only [zpow_negSucc]
    rw [← map_pow (Ideal.Quotient.mk (eventuallyZeroIdeal U L)) w (n + 1)]
    exact mk_inv (w ^ (n + 1))

variable {Sf : Type} [Field Sf] [Algebra (UP U k) Sf] (iota : Sf →ₐ[UP U k] UP U L)
  (P : ∀ i, B.HPlace (k i) (L i)) (V : ValuationSubring Sf)

structure IsLimitPlaceValuation : Prop where
  range : Set.range iota = BoundedDegreeClasses (k := k) U
  mem : ∀ z, z ∈ V ↔ iota z ∈ limitPlaceSet (U := U) P

variable {iota P V}

theorem IsLimitPlaceValuation.memRep (h : IsLimitPlaceValuation iota P V) {z : Sf} {w : ∀ i, L i} (hz : iota z = UltralimitFunctionField.mk U w) :
    z ∈ V ↔ ∀ᶠ i in (U : Filter ℕ), w i ∈ (P i).1 := by
  rw [h.mem]
  constructor
  · rintro ⟨f, hf, -, hP⟩
    rw [hz, mk_eq_iff] at hf
    filter_upwards [hf, hP] with i h1 h2
    rwa [← h1]
  · intro hw
    have : iota z ∈ BoundedDegreeClasses (k := k) U := h.range ▸ ⟨z, rfl⟩
    obtain ⟨f, hf, hb⟩ := this
    refine ⟨f, hf, hb, ?_⟩
    rw [hz, mk_eq_iff] at hf
    filter_upwards [hf, hw] with i h1 h2
    rwa [h1]

theorem zeroRep {z : Sf} {w : ∀ i, L i} (hz : iota z = UltralimitFunctionField.mk U w) :
    z = 0 ↔ ∀ᶠ i in (U : Filter ℕ), w i = 0 := by
  rw [← mk_eq_zero_iff, ← hz]
  exact ⟨fun h => by rw [h, map_zero], fun h => (map_eq_zero_iff iota iota.toRingHom.injective).1 h⟩

theorem IsLimitPlaceValuation.eqM (h : IsLimitPlaceValuation iota P V) {a b : Sf} {wa wb : ∀ i, L i} (ha : iota a = UltralimitFunctionField.mk U wa)
    (hb : iota b = UltralimitFunctionField.mk U wb) :
    ValuationEqByMembership V a b ↔ ∀ᶠ i in (U : Filter ℕ), ValuationEqByMembership (P i).1 (wa i) (wb i) := by
  have hab : iota (a * b⁻¹) = UltralimitFunctionField.mk U (fun i => wa i * (wb i)⁻¹) := by
    rw [mk_mul, mk_inv, map_mul, map_inv₀, ha, hb]
  have hba : iota (b * a⁻¹) = UltralimitFunctionField.mk U (fun i => wb i * (wa i)⁻¹) := by
    rw [mk_mul, mk_inv, map_mul, map_inv₀, ha, hb]
  unfold ValuationEqByMembership
  simp only [ne_eq, zeroRep ha, zeroRep hb, h.memRep hab, h.memRep hba, Filter.eventually_and,
    Ultrafilter.eventually_or, Ultrafilter.eventually_not]

theorem IsLimitPlaceValuation.lt1 (h : IsLimitPlaceValuation iota P V) {a : Sf} {wa : ∀ i, L i} (ha : iota a = UltralimitFunctionField.mk U wa) :
    V.valuation a < 1 ↔ ∀ᶠ i in (U : Filter ℕ), (P i).1.valuation (wa i) < 1 := by
  have hi : iota a⁻¹ = UltralimitFunctionField.mk U (fun i => (wa i)⁻¹) := by rw [mk_inv, map_inv₀, ha]
  simp only [lt_one_iff, zeroRep ha, h.memRep hi, Ultrafilter.eventually_or, Ultrafilter.eventually_not]

theorem IsLimitPlaceValuation.le (h : IsLimitPlaceValuation iota P V) {a b : Sf} {wa wb : ∀ i, L i} (ha : iota a = UltralimitFunctionField.mk U wa)
    (hb : iota b = UltralimitFunctionField.mk U wb) :
    V.valuation a ≤ V.valuation b ↔ ∀ᶠ i in (U : Filter ℕ), (P i).1.valuation (wa i) ≤ (P i).1.valuation (wb i) := by
  have hab : iota (a * b⁻¹) = UltralimitFunctionField.mk U (fun i => wa i * (wb i)⁻¹) := by
    rw [mk_mul, mk_inv, map_mul, map_inv₀, ha, hb]
  simp only [le_iff, ne_eq, zeroRep ha, zeroRep hb, h.memRep hab, Filter.eventually_and,
    Ultrafilter.eventually_or, Ultrafilter.eventually_not]

theorem IsLimitPlaceValuation.ord_iff (h : IsLimitPlaceValuation iota P V) (τ : ∀ i, L i)
    (hτ : ∀ i, (P i).1.valuation (τ i) < 1 ∧
      ∀ y, (P i).1.valuation y < 1 → (P i).1.valuation y ≤ (P i).1.valuation (τ i))
    (t0 : Sf) (ht0 : iota t0 = UltralimitFunctionField.mk U τ) {x : Sf} {y : ∀ i, L i} (hx : iota x = UltralimitFunctionField.mk U y) (e : ℤ) :
    HasValuationSubringOrder V x e ↔ ∀ᶠ i in (U : Filter ℕ), HasValuationSubringOrder (P i).1 (y i) e := by
  have h1 : V.valuation t0 < 1 := (h.lt1 ht0).2 (Filter.Eventually.of_forall fun i => (hτ i).1)
  have h2 : ∀ z : Sf, V.valuation z < 1 → V.valuation z ≤ V.valuation t0 := by
    intro z hz
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (iota z)
    have hw' : iota z = UltralimitFunctionField.mk U w := hw.symm
    rw [h.le hw' ht0]
    filter_upwards [(h.lt1 hw').1 hz] with i hi
    exact (hτ i).2 _ hi
  have hte : iota (t0 ^ e) = UltralimitFunctionField.mk U (fun i => τ i ^ e) := by rw [mk_zpow, map_zpow₀, ht0]
  rw [hasValuationSubringOrder_iff V h1 h2, h.eqM hx hte]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun i => ?_)
  exact (hasValuationSubringOrder_iff _ (hτ i).1 (hτ i).2 _ _).symm

end LimitValuationOrder
end G
end PadicSections
