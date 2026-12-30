import Gln.ForMathlib.Projective.Cone.Proportional
import Gln.ForMathlib.Valuation.AbsoluteValue.Basic
import Gln.ForMathlib.Valuation.Congruence

namespace Finset

variable {Γ α β : Type*} [LinearOrderedCommGroupWithZero Γ]

theorem mul₀_sup (c : Γ) (s : Finset α) (f : α → Γ) : c * s.sup f = s.sup fun a ↦ c * f a :=
  apply_sup_eq_sup_comp_of_linearOrder (c * ·) mul_right_mono (by simp [bot_eq_zero])

theorem sup_mul₀_sup (s : Finset α) (t : Finset β) (f : α → Γ) (g : β → Γ) :
    s.sup f * t.sup g = s.sup fun a ↦ t.sup fun b ↦ f a * g b := by
  simp only [← mul₀_sup, mul_comm _ (t.sup g)]

end Finset

section MaxValue

variable {K Γ₀ F κ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [Fintype κ] [FunLike F K Γ₀]

def maxValue (f : F) (x : κ → K) : Γ₀ := Finset.univ.sup fun c => f (x c)

theorem le_maxValue (f : F) (x : κ → K) (c : κ) : f (x c) ≤ maxValue f x :=
  Finset.le_sup (f := fun c => f (x c)) (Finset.mem_univ c)

theorem maxValue_le_iff {f : F} {x : κ → K} {γ : Γ₀} : maxValue f x ≤ γ ↔ ∀ c, f (x c) ≤ γ := by
  simp [maxValue]

theorem maxValue_le_of_range_subset {κ' : Type*} [Fintype κ'] (f : F) {x : κ → K} {y : κ' → K}
    (subset : Set.range x ⊆ Set.range y) : maxValue f x ≤ maxValue f y := by
  obtain ⟨e, rfl⟩ := Set.range_subset_range_iff_exists_comp.1 subset
  exact maxValue_le_iff.2 fun c => le_maxValue f y (e c)

theorem maxValue_eq_of_forall_le {f : F} {x : κ → K} {o : κ} (largest : ∀ c, f (x c) ≤ f (x o)) :
    maxValue f x = f (x o) :=
  (maxValue_le_iff.2 largest).antisymm (le_maxValue f x o)

theorem exists_eq_maxValue [Nonempty κ] (f : F) (x : κ → K) : ∃ c, f (x c) = maxValue f x := by
  obtain ⟨c, -, eq⟩ := Finset.univ.exists_mem_eq_sup Finset.univ_nonempty fun c => f (x c)
  exact ⟨c, eq.symm⟩

variable [Field K] [MonoidWithZeroHomClass F K Γ₀]

theorem maxValue_smul (f : F) (μ : K) (x : κ → K) : maxValue f (μ • x) = f μ * maxValue f x := by
  simp only [maxValue, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul₀_sup]

theorem maxValue_segre_eq_mul {κ' : Type*} [Fintype κ'] (f : F) (x : κ → K) (y : κ' → K) :
    maxValue f (fun i : κ × κ' => x i.1 * y i.2) = maxValue f x * maxValue f y := by
  simp only [maxValue, ← Finset.univ_product_univ, Finset.sup_product_left, map_mul,
    Finset.sup_mul₀_sup]

theorem maxValue_pow [Nonempty κ] (f : F) (x : κ → K) (m : ℕ) :
    maxValue f (fun i => x i ^ m) = maxValue f x ^ m := by
  obtain ⟨c, largest⟩ := exists_eq_maxValue f x
  refine (maxValue_le_iff.2 fun i => ?_).antisymm ?_
  · grw [map_pow, le_maxValue f x]
  · rw [← largest, ← map_pow]
    exact le_maxValue f (fun i => x i ^ m) c

@[simp] theorem maxValue_eq_zero_iff {f : F} {x : κ → K} : maxValue f x = 0 ↔ x = 0 := by
  rw [← le_zero_iff, maxValue_le_iff]
  simp [funext_iff]

theorem maxValue_pos (f : F) {x : κ → K} (ne : x ≠ 0) : 0 < maxValue f x := by
  simpa [zero_lt_iff] using ne

end MaxValue

namespace Valuation

variable {K : Type} {Γ κ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] [Fintype κ]
  {v : Valuation K Γ} {x y z : κ → K} {j : κ}

theorem eq_maxValue_iff (ne : x j ≠ 0) : v (x j) = maxValue v x ↔ ∀ c, v (x c / x j) ≤ 1 := by
  simp [div_le_one₀ (v.pos_iff.2 ne), le_antisymm_iff, le_maxValue, maxValue_le_iff]

variable (v x y) in
def SameReduction : Prop := ∀ c d, v (x c * y d - x d * y c) < maxValue v x * maxValue v y

theorem sameReduction_refl (hx : x ≠ 0) : v.SameReduction x x := fun _ _ => by
  simp [mul_comm, maxValue_pos v hx]

theorem SameReduction.eq_maxValue (h : v.SameReduction x y) (hx : v (x j) = maxValue v x) :
    v (y j) = maxValue v y := by
  have : Nonempty κ := ⟨j⟩
  obtain ⟨d, hd⟩ := exists_eq_maxValue v y
  refine (le_maxValue ..).antisymm
    (le_of_mul_le_mul_left ?_ (left_ne_zero_of_mul (h j j).ne_zero).pos)
  calc maxValue v x * maxValue v y = v (x j * y d) := by rw [map_mul, hx, hd]
    _ = v (x d * y j) := (v.map_eq_of_sub_lt (by simpa [hx, hd] using h d j)).symm
    _ ≤ maxValue v x * v (y j) := by grw [map_mul, le_maxValue v x]

theorem sameReduction_iff_forall_sub_lt (hx : v (x j) = maxValue v x) :
    v.SameReduction x y ↔ x j ≠ 0 ∧ y j ≠ 0 ∧ ∀ c, v (y c / y j - x c / x j) < 1 := by
  have minor (x_ne : x j ≠ 0) (y_ne : y j ≠ 0) (hy : v (y j) = maxValue v y) : v.SameReduction x y ↔
      ∀ c d, v (x c / x j * (y d / y j) - y c / y j * (x d / x j)) < 1 := by
    simp [SameReduction, ← hx, ← hy, div_mul_div_comm, mul_comm (y _), ← sub_div, div_lt_one₀,
      zero_lt_iff, x_ne, y_ne]
  refine ⟨fun h => ?_, fun ⟨x_ne, y_ne, close⟩ => ?_⟩
  · have hy := h.eq_maxValue hx
    have ⟨x_ne, y_ne⟩ : x j ≠ 0 ∧ y j ≠ 0 := by simpa [← hx, ← hy] using (h j j).ne_zero
    exact ⟨x_ne, y_ne, by simpa [x_ne, y_ne] using (minor x_ne y_ne hy).1 h j⟩
  have x_le : ∀ c, v (x c / x j) ≤ 1 := (eq_maxValue_iff x_ne).1 hx
  have y_le (c) : v (y c / y j) ≤ 1 := by simpa using v.map_add_le (close c).le (x_le c)
  exact (minor x_ne y_ne ((eq_maxValue_iff y_ne).2 y_le)).2 fun c d => by
    simpa using v.map_mul_sub_mul_lt ((v.map_sub_swap ..).trans_lt (close c))
      (close d) (y_le c) (x_le d)

variable [Nonempty κ]

theorem SameReduction.trans_left (hy : v.SameReduction x y) (hz : v.SameReduction x z) :
    v.SameReduction y z := by
  obtain ⟨j, hx⟩ := exists_eq_maxValue v x
  rw [sameReduction_iff_forall_sub_lt (hy.eq_maxValue hx)]
  rw [sameReduction_iff_forall_sub_lt hx] at hy hz
  exact ⟨hy.2.1, hz.2.1, fun c => by simpa using v.map_sub_lt (hz.2.2 c) (hy.2.2 c)⟩

theorem sameReduction_of_inertial (g : K →+* K) (inertial : ∀ a, v a ≤ 1 → v (g a - a) < 1)
    (hx : x ≠ 0) {μ : K} (conj : g ∘ x = μ • y) : v.SameReduction x y := by
  obtain ⟨j, largest⟩ := exists_eq_maxValue v x
  have x_ne : x j ≠ 0 := v.pos_iff.1 ((maxValue_pos v hx).trans_eq largest.symm)
  have image (c) : g (x c) = μ * y c := congrFun conj c
  have ⟨μ_ne, y_ne⟩ : μ ≠ 0 ∧ y j ≠ 0 := by simpa [image] using (map_ne_zero g).2 x_ne
  refine (sameReduction_iff_forall_sub_lt largest).2 ⟨x_ne, y_ne, fun c ↦ ?_⟩
  simpa [image, mul_div_mul_left, μ_ne] using inertial _ ((eq_maxValue_iff x_ne).1 largest c)

end Valuation
