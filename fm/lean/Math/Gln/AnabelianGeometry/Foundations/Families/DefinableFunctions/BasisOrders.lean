import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.DefinableFunctions.ClosureProperties
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.DivisorDegree
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.ProductInverse
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisorDegree
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldRamification.DegreeOnePlace

noncomputable section

namespace PadicSections
namespace G
namespace DefinableFunctionsPart1

open B HR UltralimitFunctionField

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem ordIs_iff {V : HPlace K F} {t : F} (ht : IsUnif V t) (Y : F) (e : ℤ) :
    OrdIs V Y e ↔ V.1.valuation Y = V.1.valuation t ^ e := by
  constructor
  · rintro ⟨t', h1, h2, h3⟩
    rw [h3, valuation_eq_of_isUnif₉ ⟨h1, h2⟩ ht]
  · intro h; exact ⟨t, ht.1, ht.2, h⟩

theorem ordIs_unif {V : HPlace K F} {Y : F} {e : ℤ} (h : OrdIs V Y e) :
    ∃ t, IsUnif V t ∧ V.1.valuation Y = V.1.valuation t ^ e := by
  obtain ⟨t, h1, h2, h3⟩ := h; exact ⟨t, ⟨h1, h2⟩, h3⟩

theorem zpow_inj {V : HPlace K F} {t : F} (ht : IsUnif V t) {a b : ℤ}
    (h : V.1.valuation t ^ a = V.1.valuation t ^ b) : a = b :=
  (zpow_right_strictAnti₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)) ht.1).injective h

theorem zpow_lt_iff {V : HPlace K F} {t : F} (ht : IsUnif V t) {a b : ℤ} :
    V.1.valuation t ^ a < V.1.valuation t ^ b ↔ b < a := by
  have hsa := zpow_right_strictAnti₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)) ht.1
  exact ⟨fun h => lt_of_not_ge (fun hc => absurd h (not_lt.2 (hsa.antitone hc))), fun h => hsa h⟩

theorem zpow_le_iff {V : HPlace K F} {t : F} (ht : IsUnif V t) {a b : ℤ} :
    V.1.valuation t ^ a ≤ V.1.valuation t ^ b ↔ b ≤ a := by
  have hsa := zpow_right_strictAnti₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)) ht.1
  exact ⟨fun h => le_of_not_gt (fun hc => absurd (hsa hc) (not_lt.2 h)), fun h => hsa.antitone h⟩

theorem ordIs_unique {V : HPlace K F} {Y : F} {e e' : ℤ} (h : OrdIs V Y e) (h' : OrdIs V Y e') :
    e = e' := by
  obtain ⟨t, ht, h1⟩ := ordIs_unif h
  rw [ordIs_iff ht] at h'
  exact zpow_inj ht (h1.symm.trans h')

theorem ordIs_ne_zero {V : HPlace K F} {Y : F} {e : ℤ} (h : OrdIs V Y e) : Y ≠ 0 := by
  obtain ⟨t, ht, h1⟩ := ordIs_unif h
  rintro rfl
  rw [map_zero] at h1
  exact zpow_ne_zero e (B.Voc_unif_ne_zero V ht) h1.symm

theorem ordIs_of_div {V : HPlace K F} (hu : ∃ t, IsUnif V t) {Y : F} {E : HDiv K F}
    (hE : IsDivOf K F Y E) : OrdIs V Y (E V) := by
  obtain ⟨t, ht⟩ := hu
  exact (ordIs_iff ht Y _).2 (hE V t ht)

theorem val_const (V : HPlace K F) {c : K} (hc : c ≠ 0) : V.1.valuation (algebraMap K F c) = 1 := by
  have h1 : V.1.valuation (algebraMap K F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap K F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have hpos : 0 < V.1.valuation (algebraMap K F c) := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hc
  exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

theorem valAt_exists {V : HPlace K F} (hd : V.deg = 1) (y : F) : ∃ a : K, ValAt V y a := by
  by_cases hy : y ∈ V.1
  · obtain ⟨c, hc⟩ := exists_const_valuation_sub_lt_one_of_deg_one V hd y hy
    exact ⟨c, fun _ => hc, fun h => absurd hy h⟩
  · exact ⟨0, fun h => absurd h hy, fun _ => rfl⟩

theorem definableFunctions_lemma1 (hK : IsAlgClosed K) (hF : IsFunField K F) {g : ℤ} (hg : IsGenus K F g)
    {Y : F} (hY : Y ≠ 0) {E : HDiv K F} (hE : IsDivOf K F Y E) (V : HPlace K F) :
    -(E V) ≤ functionDegree₂ K F Y := by
  classical
  by_cases h : 0 ≤ E V
  · have := Nat.cast_nonneg (α := ℤ) (functionDegree₂ K F Y); omega
  · have hle : ∀ W, (Finsupp.single V (-(E V)) : HDiv K F) W ≤ poleDiv E W := by
      intro W
      rw [Finsupp.single_apply]
      split_ifs with hW
      · subst hW; simp [poleDiv, Finsupp.mapRange_apply]
      · simp [poleDiv, Finsupp.mapRange_apply]
    have hdeg := divisor_deg_mono hle
    have := hK
    obtain ⟨-, -, -, -, -, hd1, -⟩ := PadicSections.V.CBaseT_base K F hF
    rw [divisor_deg_single₇, hd1 V] at hdeg
    have h1 : 1 ≤ (poleDiv E).deg := by push_cast at hdeg; omega
    have := fdeg_eq_deg_poleDivisor K F g hK hF hg Y (poleDiv E) hY ⟨E, hE, rfl⟩ h1
    show -(E V) ≤ (Module.finrank _ F : ℤ)
    push_cast at hdeg; omega

theorem ordIs_abs_le (hK : IsAlgClosed K) (hF : IsFunField K F) {g : ℤ} (hg : IsGenus K F g)
    {V : HPlace K F} {Y : F} {e : ℤ} (h : OrdIs V Y e) :
    -(functionDegree₂ K F Y : ℤ) ≤ e ∧ e ≤ functionDegree₂ K F Y := by
  have hY := ordIs_ne_zero h
  have := hK
  obtain ⟨-, hu, hdiv, -, -, -, -⟩ := PadicSections.V.CBaseT_base K F hF
  obtain ⟨E, hE⟩ := hdiv Y hY
  have he : E V = e := ordIs_unique (ordIs_of_div (hu V) hE) h
  have hE' : IsDivOf K F Y⁻¹ (-E) := fun W t ht => by
    rw [map_inv₀, hE W t ht, Finsupp.neg_apply, zpow_neg]
  have h1 := definableFunctions_lemma1 hK hF hg hY hE V
  have h2 := definableFunctions_lemma1 hK hF hg (inv_ne_zero hY) hE' V
  rw [fdeg_inv, Finsupp.neg_apply, neg_neg] at h2
  omega

theorem clear_step {V : HPlace K F} {x w : F} {e : ℤ} (hx : OrdIs V x e) (hw : OrdIs V w e)
    {a : K} (ha : ValAt V (x * w⁻¹) a) {e' : ℤ} (h' : OrdIs V (x + algebraMap K F (-a) * w) e') :
    e < e' := by
  obtain ⟨t, ht, hwt⟩ := ordIs_unif hw
  rw [ordIs_iff ht] at hx h'
  have hw0 : w ≠ 0 := ordIs_ne_zero ((ordIs_iff ht _ _).2 hwt)
  have hq : V.1.valuation (x * w⁻¹) = 1 := by
    rw [map_mul, map_inv₀, hx, hwt, mul_inv_cancel₀ (zpow_ne_zero _ (B.Voc_unif_ne_zero V ht))]
  have hmem : x * w⁻¹ ∈ V.1 := (V.1.valuation_le_one_iff _).1 hq.le
  have hlt := ha.1 hmem
  have heq : x + algebraMap K F (-a) * w = (x * w⁻¹ - algebraMap K F a) * w := by
    rw [map_neg]; field_simp; ring
  rw [heq, map_mul, hwt] at h'
  have : V.1.valuation t ^ e' < V.1.valuation t ^ e := by
    rw [← h']
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 (zpow_ne_zero _ (B.Voc_unif_ne_zero V ht))) hlt
  exact (zpow_lt_iff ht).1 this

theorem val_sum_min {V : HPlace K F} {t : F} (ht : IsUnif V t) {M : ℕ} (w : Fin M → F) (d : Fin M → ℤ)
    (hd : Function.Injective d) (hw : ∀ j, V.1.valuation (w j) = V.1.valuation t ^ d j)
    (c : Fin M → K) (j₀ : Fin M) (hj₀ : c j₀ ≠ 0) (hmin : ∀ j, c j ≠ 0 → d j₀ ≤ d j) :
    V.1.valuation (∑ j, c j • w j) = V.1.valuation t ^ d j₀ := by
  classical
  have hv : ∀ j, V.1.valuation (c j • w j) = if c j = 0 then 0 else V.1.valuation t ^ d j := by
    intro j; split_ifs with h
    · simp [h]
    · rw [Algebra.smul_def, map_mul, val_const V h, one_mul, hw j]
  have key : V.1.valuation (∑ j ∈ Finset.univ, c j • w j) = V.1.valuation (c j₀ • w j₀) := by
    apply Valuation.map_sum_eq_of_lt _ (Finset.mem_univ _)
    intro j hj
    have hne : j ≠ j₀ := by simpa using hj
    rw [hv, hv, if_neg hj₀]
    split_ifs with h
    · exact zero_lt_iff.2 (zpow_ne_zero _ (B.Voc_unif_ne_zero V ht))
    · exact (zpow_lt_iff ht).2 (lt_of_le_of_ne (hmin j h) (fun h' => hne (hd h').symm))
  rw [key, hv, if_neg hj₀]

end DefinableFunctionsPart1
end G
end PadicSections
