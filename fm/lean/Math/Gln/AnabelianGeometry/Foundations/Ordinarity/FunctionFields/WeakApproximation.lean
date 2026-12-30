import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Hypotheses

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

def IsDiscretePlace (V : HPlace k F) : Prop :=
  ∃ t : F, IsUnif V t ∧ ∀ h : F, h ≠ 0 → ∃ n : ℤ, V.1.valuation h = V.1.valuation t ^ n

theorem place_exists_not_mem₂ (V : HPlace k F) : ∃ x : F, x ∉ V.1 := by
  by_contra h
  push Not at h
  exact V.2.2 (eq_top_iff.2 fun y _ => h y)

theorem one_lt_of_not_mem (V : HPlace k F) {x : F} (hx : x ∉ V.1) :
    1 < V.1.valuation x := by
  rw [← not_le, V.1.valuation_le_one_iff]
  exact hx

theorem valuation_uniformizer_ne_zero₅ (V : HPlace k F) {t : F} (ht : IsUnif V t) :
    V.1.valuation t ≠ 0 := by
  obtain ⟨x, hx⟩ := place_exists_not_mem₂ V
  have hx0 : x ≠ 0 := fun h => hx (h ▸ V.1.zero_mem)
  have h2 : V.1.valuation x⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (one_lt_of_not_mem V hx)
  have h3 := ht.2 _ h2
  intro h0
  rw [h0] at h3
  have h4 : V.1.valuation x⁻¹ = 0 := le_antisymm h3 zero_le
  simp [hx0] at h4

theorem zpow_lt_one (V : HPlace k F) {t : F} (ht : IsUnif V t) {n : ℤ} (hn : 0 < n) :
    V.1.valuation t ^ n < 1 :=
  zpow_lt_one₀ (zero_lt_iff.2 (valuation_uniformizer_ne_zero₅ V ht)) ht.1 hn

theorem eventually_valuation_mul_pow_lt_one (V : HPlace k F) (hV : IsDiscretePlace V) (c y : F)
    (hy : V.1.valuation y < 1) :
    ∀ᶠ r : ℕ in Filter.atTop, V.1.valuation c * V.1.valuation y ^ r < 1 := by
  obtain ⟨t, ht, hd⟩ := hV
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  obtain ⟨b, hb⟩ := hd c hc
  rw [Filter.eventually_atTop]
  refine ⟨(-b).toNat + 1, fun r hr => ?_⟩
  have h1 : V.1.valuation y ^ r ≤ V.1.valuation t ^ r := pow_le_pow_left₀ zero_le (ht.2 y hy) r
  have hb' := Int.self_le_toNat (-b)
  calc V.1.valuation c * V.1.valuation y ^ r ≤ V.1.valuation t ^ b * V.1.valuation t ^ r := by
        rw [hb]; exact mul_le_mul' le_rfl h1
    _ = V.1.valuation t ^ (b + (r : ℤ)) := by
        rw [zpow_add₀ (valuation_uniformizer_ne_zero₅ V ht), zpow_natCast]
    _ < 1 := zpow_lt_one V ht (by omega)

theorem discretePlace_not_le_of_ne (V W : HPlace k F) (hVW : V ≠ W) (hV : IsDiscretePlace V) : ¬ V.1 ≤ W.1 := by
  obtain ⟨t, ht, hd⟩ := hV
  intro hle
  have hne : V.1 ≠ W.1 := fun h => hVW (Subtype.ext h)
  obtain ⟨x, hxW, hxV⟩ : ∃ x, x ∈ W.1 ∧ x ∉ V.1 := by
    by_contra h
    push Not at h
    exact hne (le_antisymm hle fun x hx => h x hx)
  have hx0 : x ≠ 0 := fun h => hxV (h ▸ V.1.zero_mem)
  have ht0 := valuation_uniformizer_ne_zero₅ V ht
  apply W.2.2
  refine eq_top_iff.2 fun y _ => ?_
  rcases eq_or_ne y 0 with rfl | hy0
  · exact W.1.zero_mem
  obtain ⟨a, ha⟩ := hd y hy0
  obtain ⟨n, hn⟩ := hd x hx0
  have hx1 := one_lt_of_not_mem V hxV
  have hn0 : n < 0 := by
    by_contra h
    push Not at h
    have h5 := zpow_le_one₀ (zero_lt_iff.2 ht0) ht.1.le h
    rw [← hn] at h5
    exact absurd h5 (not_le.2 hx1)
  set M : ℕ := (-a).toNat with hM
  have hM1 : -a ≤ (M : ℤ) := Int.self_le_toNat (-a)
  have hM2 : (M : ℤ) + n * M ≤ 0 := by nlinarith
  have key : V.1.valuation (y * (x ^ M)⁻¹) = V.1.valuation t ^ (a - n * M) := by
    rw [map_mul, map_inv₀, map_pow, ha, hn, ← zpow_natCast, ← zpow_mul, ← zpow_neg,
      ← zpow_add₀ ht0]
    congr 1
  have hmem : y * (x ^ M)⁻¹ ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, key]
    exact zpow_le_one₀ (zero_lt_iff.2 ht0) ht.1.le (by omega)
  have hy : y = y * (x ^ M)⁻¹ * x ^ M := by
    field_simp
  rw [hy]
  exact W.1.mul_mem _ _ (hle hmem) (W.1.pow_mem hxW M)

theorem exists_one_lt_valuation_and_valuation_lt_one₄ (V W : HPlace k F) (hVW : V ≠ W) (hV : IsDiscretePlace V) (hW : IsDiscretePlace W) :
    ∃ w : F, 1 < V.1.valuation w ∧ W.1.valuation w < 1 := by
  obtain ⟨y1, hy1W, hy1V⟩ : ∃ y, y ∈ W.1 ∧ y ∉ V.1 := by
    have h := discretePlace_not_le_of_ne W V (Ne.symm hVW) hW
    by_contra h'
    push Not at h'
    exact h fun x hx => h' x hx
  obtain ⟨y2, hy2V, hy2W⟩ : ∃ y, y ∈ V.1 ∧ y ∉ W.1 := by
    have h := discretePlace_not_le_of_ne V W hVW hV
    by_contra h'
    push Not at h'
    exact h fun x hx => h' x hx
  have hy20 : y2 ≠ 0 := fun h => hy2W (h ▸ W.1.zero_mem)
  refine ⟨y1 / y2, ?_, ?_⟩
  · rw [map_div₀, lt_div_iff₀ (zero_lt_iff.2 ((map_ne_zero _).2 hy20)), one_mul]
    exact lt_of_le_of_lt ((V.1.valuation_le_one_iff _).2 hy2V) (one_lt_of_not_mem V hy1V)
  · rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hy20))]
    exact lt_of_le_of_lt ((W.1.valuation_le_one_iff _).2 hy1W) (one_lt_of_not_mem W hy2W)

theorem frac_big (V : HPlace k F) {y : F} (hy : 1 < V.1.valuation y) {r : ℕ} (hr : 0 < r) :
    V.1.valuation (y ^ r / (1 + y ^ r)) = 1 := by
  have h1 : 1 < V.1.valuation (y ^ r) := by rw [map_pow]; exact one_lt_pow₀ hy hr.ne'
  have h2 : V.1.valuation (1 + y ^ r) = V.1.valuation (y ^ r) :=
    Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact h1)
  have h3 : V.1.valuation (y ^ r) ≠ 0 := ne_of_gt (lt_trans zero_lt_one h1)
  rw [map_div₀, h2, div_self h3]

theorem frac_small (V : HPlace k F) {y : F} (hy : V.1.valuation y < 1) {r : ℕ} (hr : 0 < r) :
    V.1.valuation (y ^ r / (1 + y ^ r)) = V.1.valuation y ^ r := by
  have h1 : V.1.valuation (y ^ r) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le hy hr.ne'
  rw [map_div₀, Valuation.map_one_add_of_lt _ h1, div_one, map_pow]

theorem exists_one_lt_valuation_and_forall_valuation_lt_one (V : HPlace k F) (hD : ∀ W : HPlace k F, IsDiscretePlace W) (S : Finset (HPlace k F))
    (hS : V ∉ S) : ∃ z : F, 1 < V.1.valuation z ∧ ∀ W ∈ S, W.1.valuation z < 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := place_exists_not_mem₂ V
    exact ⟨x, one_lt_of_not_mem V hx, by simp⟩
  | insert W S hWS ih =>
    have hVW : V ≠ W := fun h => hS (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨y, hy1, hyS⟩ := ih (fun h => hS (Finset.mem_insert_of_mem h))
    obtain ⟨w, hw1, hwW⟩ := exists_one_lt_valuation_and_valuation_lt_one₄ V W hVW (hD V) (hD W)
    have hev : ∀ᶠ r : ℕ in Filter.atTop, ∀ X ∈ S, X.1.valuation w * X.1.valuation y ^ r < 1 :=
      (Filter.eventually_all_finset S).2 fun X hX => eventually_valuation_mul_pow_lt_one X (hD X) w y (hyS X hX)
    obtain ⟨r, hr, hr1⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
    by_cases hyW : W.1.valuation y ≤ 1
    · refine ⟨y ^ r * w, ?_, ?_⟩
      · rw [map_mul, map_pow]
        calc (1 : V.1.ValueGroup) < V.1.valuation w := hw1
          _ = 1 * V.1.valuation w := (one_mul _).symm
          _ ≤ V.1.valuation y ^ r * V.1.valuation w :=
              mul_le_mul' (one_le_pow₀ hy1.le) le_rfl
      · intro X hX
        rcases Finset.mem_insert.1 hX with rfl | hX
        · rw [map_mul, map_pow]
          calc X.1.valuation y ^ r * X.1.valuation w ≤ 1 * X.1.valuation w :=
                mul_le_mul' (pow_le_one₀ zero_le hyW) le_rfl
            _ = X.1.valuation w := one_mul _
            _ < 1 := hwW
        · rw [map_mul, map_pow, mul_comm]
          exact hr X hX
    · push Not at hyW
      refine ⟨w * (y ^ r / (1 + y ^ r)), ?_, ?_⟩
      · rw [map_mul, frac_big V hy1 hr1, mul_one]
        exact hw1
      · intro X hX
        rcases Finset.mem_insert.1 hX with rfl | hX
        · rw [map_mul, frac_big X hyW hr1, mul_one]
          exact hwW
        · rw [map_mul, frac_small X (hyS X hX) hr1]
          exact hr X hX

theorem exists_valuation_sub_one_lt_one_and_forall_ne_lt_one (hD : ∀ W : HPlace k F, IsDiscretePlace W) (m : ℕ) (V : Fin m → HPlace k F)
    (hV : Function.Injective V) (i : Fin m) : ∃ u : F,
      (V i).1.valuation (u - 1) < 1 ∧ ∀ j, j ≠ i → (V j).1.valuation u < 1 := by
  classical
  obtain ⟨z, hz1, hzS⟩ := exists_one_lt_valuation_and_forall_valuation_lt_one (V i) hD ((Finset.univ.erase i).image V) (by
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, not_exists, not_and]
    intro j hj h
    exact hj (hV h))
  have hzi : (V i).1.valuation (1 + z) = (V i).1.valuation z :=
    Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hz1)
  have hz0 : (V i).1.valuation z ≠ 0 := ne_of_gt (lt_trans zero_lt_one hz1)
  have h1z : 1 + z ≠ 0 := by
    intro h
    rw [h, map_zero] at hzi
    exact hz0 hzi.symm
  refine ⟨z / (1 + z), ?_, fun j hj => ?_⟩
  · have he : z / (1 + z) - 1 = -1 / (1 + z) := by
      field_simp
      ring
    rw [he, map_div₀, Valuation.map_neg, map_one, hzi, one_div]
    exact inv_lt_one_of_one_lt₀ hz1
  · have hj' : (V j).1.valuation z < 1 :=
      hzS (V j) (Finset.mem_image.2 ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩, rfl⟩)
    rw [map_div₀, Valuation.map_one_add_of_lt _ hj', div_one]
    exact hj'

end

theorem placesWeakApproximationImplication_holds (q : ℕ) : PlacesWeakApproximationImplication.{u} q := by
  intro hDA k F _ _ _ _ _ hq hF m V hV i
  exact exists_valuation_sub_one_lt_one_and_forall_ne_lt_one (fun W => hDA k F hq hF W) m V hV i

end Z
end PadicSections
