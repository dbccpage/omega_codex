import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.Discrete

noncomputable section

namespace PadicSections
namespace G
namespace ValuationOrderLemmas

open B

variable {ka L : Type} [Field ka] [Field L] [Algebra ka L]

open Classical in
def ord (V : HPlace ka L) (x : L) : ℤ :=
  if h : ∃ n : ℤ, ∀ t, IsUnif V t → V.1.valuation x = V.1.valuation t ^ n then h.choose else 0

theorem exU (hL : IsFunField ka L) (V : HPlace ka L) : ∃ t, IsUnif V t :=
  let ⟨t, ht, _⟩ := (PadicSections.H.placesDiscreteFiniteDegree_holds ka L hL V).1; ⟨t, ht⟩

theorem unif_val_eq {V : HPlace ka L} {t t' : L} (ht : IsUnif V t) (ht' : IsUnif V t') :
    V.1.valuation t = V.1.valuation t' :=
  le_antisymm (ht'.2 t ht.1) (ht.2 t' ht'.1)

theorem val_pos {V : HPlace ka L} {t : L} (ht : IsUnif V t) : 0 < V.1.valuation t :=
  lt_of_le_of_ne zero_le (Voc_unif_ne_zero V ht).symm

theorem ord_spec (hL : IsFunField ka L) (V : HPlace ka L) {x : L} (hx : x ≠ 0) {t : L}
    (ht : IsUnif V t) : V.1.valuation x = V.1.valuation t ^ ord V x := by
  obtain ⟨t0, ht0, hall⟩ := (PadicSections.H.placesDiscreteFiniteDegree_holds ka L hL V).1
  have hex : ∃ n : ℤ, ∀ t, IsUnif V t → V.1.valuation x = V.1.valuation t ^ n := by
    obtain ⟨n, hn⟩ := hall x hx
    exact ⟨n, fun t' ht' => by rw [hn, unif_val_eq ht0 ht']⟩
  unfold ord
  rw [dif_pos hex]
  exact hex.choose_spec t ht

theorem zpow_le_iff {V : HPlace ka L} {t : L} (ht : IsUnif V t) (m n : ℤ) :
    V.1.valuation t ^ m ≤ V.1.valuation t ^ n ↔ n ≤ m :=
  zpow_le_zpow_iff_right_of_lt_one₀ (val_pos ht) ht.1

theorem le_iff (hL : IsFunField ka L) (V : HPlace ka L) {x : L} (hx : x ≠ 0) {t : L}
    (ht : IsUnif V t) (m : ℤ) : V.1.valuation x ≤ V.1.valuation t ^ m ↔ m ≤ ord V x := by
  rw [ord_spec hL V hx ht, zpow_le_iff ht]

theorem le_one_iff (hL : IsFunField ka L) (V : HPlace ka L) {x : L} (hx : x ≠ 0) :
    x ∈ V.1 ↔ 0 ≤ ord V x := by
  obtain ⟨t, ht⟩ := exU hL V
  rw [← V.1.valuation_le_one_iff, ← le_iff hL V hx ht, zpow_zero]

theorem lt_one_iff (hL : IsFunField ka L) (V : HPlace ka L) {x : L} (hx : x ≠ 0) :
    V.1.valuation x < 1 ↔ 0 < ord V x := by
  obtain ⟨t, ht⟩ := exU hL V
  rw [ord_spec hL V hx ht, ← zpow_zero (V.1.valuation t),
    zpow_lt_zpow_iff_right_of_lt_one₀ (val_pos ht) ht.1]

theorem ord_eq_of (hL : IsFunField ka L) (V : HPlace ka L) {x : L} (hx : x ≠ 0) {t : L}
    (ht : IsUnif V t) {n : ℤ} (h : V.1.valuation x = V.1.valuation t ^ n) : ord V x = n := by
  have h2 := ord_spec hL V hx ht
  rw [h] at h2
  exact le_antisymm ((zpow_le_iff ht _ _).1 h2.le) ((zpow_le_iff ht _ _).1 h2.ge)

theorem ord_mul (hL : IsFunField ka L) (V : HPlace ka L) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    ord V (x * y) = ord V x + ord V y := by
  obtain ⟨t, ht⟩ := exU hL V
  apply ord_eq_of hL V (mul_ne_zero hx hy) ht
  rw [map_mul, ord_spec hL V hx ht, ord_spec hL V hy ht, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem ord_inv (hL : IsFunField ka L) (V : HPlace ka L) {x : L} (hx : x ≠ 0) :
    ord V x⁻¹ = - ord V x := by
  obtain ⟨t, ht⟩ := exU hL V
  apply ord_eq_of hL V (inv_ne_zero hx) ht
  rw [map_inv₀, ord_spec hL V hx ht, zpow_neg]

theorem ord_zpow (hL : IsFunField ka L) (V : HPlace ka L) {x : L} (hx : x ≠ 0) (k : ℤ) :
    ord V (x ^ k) = k * ord V x := by
  obtain ⟨t, ht⟩ := exU hL V
  apply ord_eq_of hL V (zpow_ne_zero k hx) ht
  rw [map_zpow₀, ord_spec hL V hx ht, ← zpow_mul, mul_comm]

theorem ord_unif (hL : IsFunField ka L) (V : HPlace ka L) {t : L} (ht : IsUnif V t) :
    ord V t = 1 :=
  ord_eq_of hL V (fun h => Voc_unif_ne_zero V ht (by rw [h, map_zero])) ht (zpow_one _).symm

theorem ord_add (hL : IsFunField ka L) (V : HPlace ka L) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x + y ≠ 0) : min (ord V x) (ord V y) ≤ ord V (x + y) := by
  obtain ⟨t, ht⟩ := exU hL V
  rw [← le_iff hL V hxy ht]
  refine (V.1.valuation.map_add x y).trans (max_le ?_ ?_)
  · rw [le_iff hL V hx ht]; exact min_le_left _ _
  · rw [le_iff hL V hy ht]; exact min_le_right _ _

theorem inL_iff_eq_zero_or_ord_ge (hL : IsFunField ka L) (D : HDiv ka L) (x : L) :
    InL D x ↔ x = 0 ∨ ∀ V, -(D V) ≤ ord V x := by
  by_cases hx : x = 0
  · subst hx; simp only [true_or, iff_true]; intro V t _; simp
  simp only [hx, false_or]
  constructor
  · intro h V
    obtain ⟨t, ht⟩ := exU hL V
    exact (le_iff hL V hx ht _).1 (h V t ht)
  · intro h V t ht
    exact (le_iff hL V hx ht _).2 (h V)

end ValuationOrderLemmas
end G
end PadicSections
