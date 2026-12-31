import Gln.AnabelianGeometry.SectionConjecture.Statement.ConstantReduction

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open scoped IntermediateField Classical

section
variable {F : Type} [Field F] {w : ValuationSubring F}

@[simp] theorem ord_zero : ord w 0 = 0 := by unfold ord; split_ifs <;> simp

@[simp] theorem ord_one : ord w 1 = 0 := by unfold ord; split_ifs <;> simp

theorem ord_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : ord w (x * y) = ord w x + ord w y := by
  unfold ord; split_ifs
  · rw [map_mul, WithZero.log_mul (by simpa using hx) (by simpa using hy)]; ring
  · simp

@[simp] theorem ord_inv (x : F) : ord w x⁻¹ = -ord w x := by
  unfold ord; split_ifs <;> simp

@[simp] theorem ord_neg (x : F) : ord w (-x) = ord w x := by
  unfold ord; split_ifs <;> simp

theorem ord_div {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : ord w (x / y) = ord w x - ord w y := by
  rw [div_eq_mul_inv, ord_mul hx (inv_ne_zero hy), ord_inv]; ring

theorem ord_zpow (x : F) (n : ℤ) : ord w (x ^ n) = n * ord w x := by
  unfold ord; split_ifs <;> simp

theorem ord_pow (x : F) (n : ℕ) : ord w (x ^ n) = n * ord w x := by
  simpa using ord_zpow (w := w) x n

theorem ne_zero_of_ord {x : F} (h : ord w x ≠ 0) : x ≠ 0 := fun e => h (by simp [e])

variable (hw : IsDiscreteValuationRing w)
include hw

theorem mem_iff_ord {x : F} : x ∈ w ↔ 0 ≤ ord w x := by
  have h : x ∈ w ↔ (IsDiscreteValuationRing.maximalIdeal w).valuation F x ≤ 1 := by
    constructor
    · intro h; exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ (⟨x, h⟩ : w)
    · intro h
      obtain ⟨a, rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one h
      exact a.2
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [h, ord, dite_eq_left hw, neg_nonneg, ← WithZero.log_one, WithZero.log_le_log (by simpa using hx) one_ne_zero]

theorem mem_nonunits_iff_ord {x : F} : x ∈ w.nonunits ↔ x = 0 ∨ 0 < ord w x := by
  rw [ValuationSubring.mem_nonunits_iff_or, mem_iff_ord hw, ord_inv]; simp

theorem exists_ord_eq_one : ∃ π : F, ord w π = 1 := by
  obtain ⟨π, h⟩ := (IsDiscreteValuationRing.maximalIdeal w).valuation_exists_uniformizer F
  exact ⟨π, by rw [ord, dite_eq_left hw, h]; simp⟩

theorem ord_le_iff {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : ord w x ≤ ord w y ↔ y / x ∈ w := by
  rw [mem_iff_ord hw, ord_div hy hx, sub_nonneg]

theorem le_ord_add {x y : F} {n : ℤ} (hx : x = 0 ∨ n ≤ ord w x) (hy : y = 0 ∨ n ≤ ord w y) :
    x + y = 0 ∨ n ≤ ord w (x + y) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simpa using hy
  rcases eq_or_ne y 0 with rfl | hy0
  · simpa using hx
  rcases eq_or_ne (x + y) 0 with h | h
  · exact .inl h
  obtain ⟨π, hπ⟩ := exists_ord_eq_one hw
  have h0 : π ^ n ≠ 0 := zpow_ne_zero _ (ne_zero_of_ord (by rw [hπ]; simp))
  have e : n = ord w (π ^ n) := by rw [ord_zpow, hπ, mul_one]
  have hx := hx.resolve_left hx0
  have hy := hy.resolve_left hy0
  rw [e, ord_le_iff hw h0 (by assumption)] at hx hy
  right
  rw [e, ord_le_iff hw h0 h, add_div]
  exact add_mem hx hy

theorem ord_add_eq_left {x y : F} (hx : x ≠ 0) (hy : y = 0 ∨ ord w x < ord w y) :
    x + y ≠ 0 ∧ ord w (x + y) = ord w x := by
  have h2 : ¬(x + y = 0 ∨ ord w x + 1 ≤ ord w (x + y)) := fun h => by
    have := le_ord_add hw h (y := -y) (by simpa [Int.add_one_le_iff] using hy)
    simp [hx] at this
  have h1 := le_ord_add hw (.inr (le_refl (ord w x))) (hy.imp id le_of_lt)
  push Not at h2
  exact ⟨h2.1, by have := h1.resolve_left h2.1; omega⟩

theorem ord_eq_zero_iff {x : F} : ord w x = 0 ↔ x ∈ w ∧ x⁻¹ ∈ w := by
  rw [mem_iff_ord hw, mem_iff_ord hw, ord_inv]; omega

theorem le_ord_sum {ι : Type*} (s : Finset ι) {f : ι → F} {n : ℤ} (h : ∀ i ∈ s, f i = 0 ∨ n ≤ ord w (f i)) :
    ∑ i ∈ s, f i = 0 ∨ n ≤ ord w (∑ i ∈ s, f i) :=
  Finset.sum_induction f (fun x => x = 0 ∨ n ≤ ord w x) (fun _ _ => le_ord_add hw) (.inl rfl) h

theorem ord_map {L : Type} [Field L] (i : F →+* L) {w' : ValuationSubring L} (hw' : IsDiscreteValuationRing w')
    (h : ∀ x, i x ∈ w' ↔ x ∈ w) : ∃ e : ℕ, 0 < e ∧ ∀ f, ord w' (i f) = e * ord w f := by
  obtain ⟨π, hπ⟩ := exists_ord_eq_one hw
  have h0 : π ≠ 0 := ne_zero_of_ord (by rw [hπ]; simp)
  have he : 0 < ord w' (i π) := by
    have := h π⁻¹
    rw [mem_iff_ord hw, mem_iff_ord hw', map_inv₀, ord_inv, ord_inv, hπ] at this
    omega
  refine ⟨(ord w' (i π)).toNat, by omega, fun f => ?_⟩
  rw [Int.toNat_of_nonneg he.le]
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hp : π ^ ord w f ≠ 0 := zpow_ne_zero _ h0
  have : ord w (f / π ^ ord w f) = 0 := by rw [ord_div hf hp, ord_zpow, hπ]; ring
  rw [ord_eq_zero_iff hw, ← h, ← h, map_inv₀, ← ord_eq_zero_iff hw', map_div₀,
    ord_div ((map_ne_zero i).2 hf) ((map_ne_zero i).2 hp), map_zpow₀, ord_zpow] at this
  linarith

theorem ord_map_of_surjective {L : Type} [Field L] (i : F →+* L) (hi : Function.Surjective i) {w' : ValuationSubring L}
    (hw' : IsDiscreteValuationRing w') (h : ∀ x, i x ∈ w' ↔ x ∈ w) (f : F) : ord w' (i f) = ord w f := by
  obtain ⟨e, he, H⟩ := ord_map hw i hw' h
  obtain ⟨π, hπ⟩ := exists_ord_eq_one hw'
  obtain ⟨π, rfl⟩ := hi π
  rw [H] at hπ
  have : (e : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (by omega) hπ
  rw [H, this, one_mul]
end

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem ord_const (w : Place k F) (a : k) : ord w.1 (algebraMap k F a) = 0 := by
  by_cases hw : IsDiscreteValuationRing w.1
  · rw [ord_eq_zero_iff hw, ← map_inv₀]; exact ⟨w.2.mem _, w.2.mem _⟩
  · simp [ord, hw]

theorem ord_smul (w : Place k F) {a : k} (ha : a ≠ 0) (x : F) : ord w.1 (a • x) = ord w.1 x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [Algebra.smul_def, ord_mul (by simpa using ha) hx, ord_const, zero_add]

theorem mem_span_ord (hF : RiemannRochForCurve k F) (d : Place k F → ℤ) {S : Set F} (hS : ∀ f ≠ 0, f ∈ S ↔ ∀ w, d w ≤ ord w.1 f) (f : F) :
    f ∈ Submodule.span k S ↔ f = 0 ∨ ∀ w, d w ≤ ord w.1 f := by
  constructor
  · intro h
    have : ∀ w, f = 0 ∨ d w ≤ ord w.1 f := fun w => by
      induction h using Submodule.span_induction with
      | mem x hx => exact (eq_or_ne x 0).imp id fun h0 => (hS x h0).1 hx w
      | zero => exact .inl rfl
      | add x y _ _ hx hy => exact le_ord_add (hF.isDiscreteValuationRingPlace w) hx hy
      | smul a x _ hx =>
        rcases eq_or_ne a 0 with rfl | ha
        · simp
        · rw [ord_smul w ha]; simpa [ha] using hx
    exact (eq_or_ne f 0).imp id fun h0 w => (this w).resolve_left h0
  · rcases eq_or_ne f 0 with rfl | h0
    · simp
    · exact fun h => Submodule.subset_span ((hS f h0).2 (h.resolve_left h0))

theorem mem_LSpace (hF : RiemannRochForCurve k F) (D : Place k F →₀ ℤ) (f : F) : f ∈ LSpace D ↔ f = 0 ∨ ∀ w, -D w ≤ ord w.1 f :=
  mem_span_ord hF _ (fun _ _ => Iff.rfl) f

theorem value_unique (w : Place k F) {x : F} {a b : k} (ha : x - algebraMap k F a ∈ w.1.nonunits)
    (hb : x - algebraMap k F b ∈ w.1.nonunits) : a = b := by
  have h := sub_mem hb ha
  rw [sub_sub_sub_cancel_left, ← map_sub, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀] at h
  simpa [sub_eq_zero] using h.resolve_right fun h => h (w.2.mem _)

theorem IsCurve.transcendental_of_ord (hc : IsCurve k F) {w : Place k F} {f : F} (h : ord w.1 f ≠ 0) :
    Transcendental k f := fun ha => by
  obtain ⟨a, rfl⟩ := hc.const f ha
  exact h (ord_const w a)

theorem finite_ord_ne_zero (hc : IsCurve k F) (hF : RiemannRochForCurve k F) (f : F) : {w : Place k F | ord w.1 f ≠ 0}.Finite := by
  by_cases h : ∃ w : Place k F, ord w.1 f ≠ 0
  · obtain ⟨w, hw⟩ := h
    obtain ⟨-, D, hD, -⟩ := hF.poles f (hc.transcendental_of_ord hw)
    obtain ⟨-, E, hE, -⟩ := hF.poles f⁻¹ (hc.transcendental_of_ord (w := w) (by simpa using hw))
    refine (D.support ∪ E.support).finite_toSet.subset fun v hv => ?_
    simp only [Set.mem_ofPred_eq] at hv
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff, hD, hE, ord_inv]
    omega
  · push Not at h; simp [h]
end

end SectionsAndComplements.FunctionField₂
