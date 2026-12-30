import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Valuation

namespace AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open scoped IntermediateField 
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]


theorem ord_spec (V : Place k F) {t f : F} (ht : IsUnif V t) (hf : f ≠ 0) :
    V.1.valuation f = V.1.valuation t ^ ord V f := by
  have hex : ∃ n : ℤ, ∃ t : F, IsUnif V t ∧ V.1.valuation f = V.1.valuation t ^ n := by
    rcases le_total (V.1.valuation f) 1 with h | h
    · obtain ⟨e, he⟩ := exists_valuation_eq_uniformizer_pow₃ V ht hf h
      exact ⟨e, t, ht, by rw [he, zpow_natCast]⟩
    · have h0 : V.1.valuation f ≠ 0 := by simpa using hf
      obtain ⟨e, he⟩ := exists_valuation_eq_uniformizer_pow₃ V ht (inv_ne_zero hf) (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)
      refine ⟨-e, t, ht, ?_⟩
      rw [zpow_neg, zpow_natCast, ← he, map_inv₀, inv_inv]
  unfold ord
  rw [dif_pos hex]
  obtain ⟨t', ht', h⟩ := hex.choose_spec
  rw [valuation_eq_of_isUniformizer₅ V ht ht']
  exact h

theorem or_pos (V : Place k F) {t : F} (ht : IsUnif V t) : 0 < V.1.valuation t :=
  zero_lt_iff.mpr (by simpa using ht.1)

theorem or_le (V : Place k F) {t : F} (ht : IsUnif V t) (m n : ℤ) :
    V.1.valuation t ^ m ≤ V.1.valuation t ^ n ↔ n ≤ m :=
  (zpow_right_strictAnti₀ (or_pos V ht) ht.2.1).le_iff_ge

theorem ord_eq_of_val (V : Place k F) {t f : F} (ht : IsUnif V t) {n : ℤ}
    (h : V.1.valuation f = V.1.valuation t ^ n) : ord V f = n := by
  have hf : f ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact (zpow_pos (or_pos V ht) n).ne h
  have h2 := ord_spec V ht hf
  rw [h] at h2
  exact le_antisymm ((or_le V ht _ _).mp h2.le) ((or_le V ht _ _).mp h2.ge)

theorem ord_zero (V : Place k F) : ord V (0 : F) = 0 := by
  unfold ord
  rw [dif_neg]
  rintro ⟨n, t, ht, h⟩
  rw [map_zero] at h
  exact (zpow_pos (or_pos V ht) n).ne h

theorem ord_one (V : Place k F) : ord V (1 : F) = 0 := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  exact ord_eq_of_val V ht (by simp)

theorem ord_unif (V : Place k F) {t : F} (ht : IsUnif V t) : ord V t = 1 := 
  ord_eq_of_val V ht (by simp)

theorem isUnif_of_ord (V : Place k F) {t : F} (h : ord V t = 1) : IsUnif V t := by
  obtain ⟨s, hs⟩ := exists_isUnif_thm V
  have h0 : t ≠ 0 := by
    rintro rfl
    rw [ord_zero] at h
    exact zero_ne_one h
  have h1 := ord_spec V hs h0
  rw [h, zpow_one] at h1
  exact ⟨h0, h1 ▸ hs.2.1, fun a ha => h1 ▸ hs.2.2 a ha⟩

theorem ord_mul (V : Place k F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) : ord V (f * g) = ord V f + ord V g := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  refine ord_eq_of_val V ht ?_
  rw [map_mul, zpow_add₀ (or_pos V ht).ne', ← ord_spec V ht hf, ← ord_spec V ht hg]

theorem ord_inv (V : Place k F) (f : F) : ord V f⁻¹ = -ord V f := by
  by_cases hf : f = 0
  · simp [hf, ord_zero]
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  refine ord_eq_of_val V ht ?_
  rw [map_inv₀, zpow_neg, ← ord_spec V ht hf]

theorem ord_div (V : Place k F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) : ord V (f / g) = ord V f - ord V g := by
  rw [div_eq_mul_inv, ord_mul V hf (inv_ne_zero hg), ord_inv, sub_eq_add_neg]

theorem ord_zpow (V : Place k F) (f : F) (n : ℤ) : ord V (f ^ n) = n * ord V f := by
  by_cases hf : f = 0
  · by_cases hn : n = 0
    · simp [hn, ord_one]
    · simp [hf, zero_zpow n hn, ord_zero]
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  refine ord_eq_of_val V ht ?_
  rw [map_zpow₀, mul_comm, zpow_mul, ← ord_spec V ht hf]

theorem ord_pow (V : Place k F) (f : F) (n : ℕ) : ord V (f ^ n) = n * ord V f := by
  rw [← zpow_natCast, ord_zpow]

theorem ord_neg (V : Place k F) (f : F) : ord V (-f) = ord V f := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  refine ord_eq_of_val V ht ?_
  rw [Valuation.map_neg, ← ord_spec V ht hf]

theorem ord_const (V : Place k F) (c : k) : ord V (algebraMap k F c) = 0 := by
  by_cases hc : c = 0
  · simp [hc, ord_zero]
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  exact ord_eq_of_val V ht (by rw [places_val_const V hc, zpow_zero])

theorem ord_smul (V : Place k F) {c : k} (hc : c ≠ 0) (f : F) : ord V (c • f) = ord V f := by
  by_cases hf : f = 0
  · simp [hf]
  rw [Algebra.smul_def, ord_mul V (by simpa using hc) hf, ord_const, zero_add]

theorem val_le_iff (V : Place k F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    V.1.valuation f ≤ V.1.valuation g ↔ ord V g ≤ ord V f := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  rw [← or_le V ht, ← ord_spec V ht hf, ← ord_spec V ht hg]

theorem val_le_zpow_iff (V : Place k F) {t : F} (ht : IsUnif V t) (f : F) (n : ℤ) :
    V.1.valuation f ≤ V.1.valuation t ^ n ↔ f = 0 ∨ n ≤ ord V f := by
  by_cases hf : f = 0
  · simp [hf]
  rw [← or_le V ht, ← ord_spec V ht hf]
  simp [hf]

theorem mem_iff_ord (V : Place k F) (f : F) : f ∈ V.1 ↔ 0 ≤ ord V f := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  have h := val_le_zpow_iff V ht f 0
  rw [zpow_zero, ValuationSubring.valuation_le_one_iff] at h
  rw [h]
  refine ⟨fun h => h.elim (fun h0 => by rw [h0, ord_zero]) id, Or.inr⟩

theorem val_lt_one_iff (V : Place k F) (f : F) : V.1.valuation f < 1 ↔ f = 0 ∨ 1 ≤ ord V f := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  rw [← val_le_zpow_iff V ht, zpow_one]
  exact ⟨ht.2.2 f, fun h => h.trans_lt ht.2.1⟩

theorem ord_add_ge (V : Place k F) {f g : F} {n : ℤ} (hf : f = 0 ∨ n ≤ ord V f) (hg : g = 0 ∨ n ≤ ord V g) :
    f + g = 0 ∨ n ≤ ord V (f + g) := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  rw [← val_le_zpow_iff V ht] at hf hg ⊢
  exact Valuation.map_add_le _ hf hg

theorem ord_sum_ge {ι : Type} (V : Place k F) (s : Finset ι) (f : ι → F) {n : ℤ}
    (hf : ∀ i ∈ s, f i = 0 ∨ n ≤ ord V (f i)) : ∑ i ∈ s, f i = 0 ∨ n ≤ ord V (∑ i ∈ s, f i) := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  rw [← val_le_zpow_iff V ht]
  exact Valuation.map_sum_le _ fun i hi => (val_le_zpow_iff V ht _ _).mpr (hf i hi)

theorem ord_add_of_lt (V : Place k F) {f g : F} (hf : f ≠ 0) (hg : g = 0 ∨ ord V f < ord V g) :
    f + g ≠ 0 ∧ ord V (f + g) = ord V f := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  have h0 : 0 < V.1.valuation f := zero_lt_iff.mpr (by simpa using hf)
  have hlt : V.1.valuation g < V.1.valuation f := by
    by_cases hg0 : g = 0
    · simpa [hg0] using h0
    · rw [← not_le, val_le_iff V hf hg0, not_le]
      exact hg.resolve_left hg0
  have h1 : V.1.valuation (f + g) = V.1.valuation f := Valuation.map_add_eq_of_lt_left _ hlt
  refine ⟨fun h => ?_, ord_eq_of_val V ht (h1.trans (ord_spec V ht hf))⟩
  rw [h, map_zero] at h1
  exact h0.ne h1

theorem ord_value (V : Place k F) {f g : F} {n : ℤ} (hg : g ≠ 0) (hn : ord V g = n) (hf : f = 0 ∨ n ≤ ord V f) :
    ∃ c : k, f - c • g = 0 ∨ n + 1 ≤ ord V (f - c • g) := by
  have hm : f / g ∈ V.1 := by
    by_cases hf0 : f = 0
    · simp [hf0]
    · rw [mem_iff_ord, ord_div V hf0 hg]
      have := hf.resolve_left hf0
      omega
  obtain ⟨c, hc⟩ := exists_value_thm V hm
  refine ⟨c, ?_⟩
  have e : f - c • g = (f / g - algebraMap k F c) * g := by
    rw [Algebra.smul_def]; field_simp
  rw [e]
  by_cases h0 : f / g - algebraMap k F c = 0
  · exact Or.inl (by rw [h0, zero_mul])
  · right
    rw [ord_mul V h0 hg]
    have := ((val_lt_one_iff V _).mp hc).resolve_left h0
    omega

theorem exists_ord_eq (V : Place k F) (n : ℤ) : ∃ f : F, f ≠ 0 ∧ ord V f = n := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  exact ⟨t ^ n, zpow_ne_zero n ht.1, by rw [ord_zpow, ord_unif V ht, mul_one]⟩

theorem const_of_algebraic {f : F} (hf : IsAlgebraic k f) : ∃ c : k, f = algebraMap k F c := by
  have h := minpoly.degree_eq_one_iff.mp (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hf.isIntegral))
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.symm⟩

end
end AbsoluteGrothendieck.ClassGroupPTorsion.C
