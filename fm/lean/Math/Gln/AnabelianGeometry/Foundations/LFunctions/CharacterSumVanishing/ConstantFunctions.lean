import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.LPolynomialDegree.PlaceOrbits
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.GaloisEquivariance
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces

noncomputable section

namespace PadicSections
namespace G
namespace ResidueValueDivisor

open B V

variable {kb F : Type} [Field kb] [Field F] [Algebra kb F]

theorem resV_eq_of_isVal {W : HPlace kb F} {f : F} {c : kb} (h : IsValueAtPlace W f c) : ConstantBaseChange.residueValue W f = c := by
  have hex : ∃ a : kb, W.1.valuation (f - algebraMap kb F a) < 1 := ⟨c, h⟩
  unfold ConstantBaseChange.residueValue
  rw [dif_pos hex]
  exact valueAtPlace_unique (Classical.choose_spec hex) h

theorem isVal_zero_iff_valuation_lt_one {W : HPlace kb F} {f : F} : IsValueAtPlace W f 0 ↔ W.1.valuation f < 1 := by
  unfold IsValueAtPlace; simp

theorem isVal_algebraMap (W : HPlace kb F) (c : kb) : IsValueAtPlace W (algebraMap kb F c) c := by
  unfold IsValueAtPlace; simp

theorem valuation_le_one_of_isVal {W : HPlace kb F} {f : F} {c : kb} (h : IsValueAtPlace W f c) :
    W.1.valuation f ≤ 1 := by
  have e : f = (f - algebraMap kb F c) + algebraMap kb F c := by ring
  rw [e]
  refine (W.1.valuation.map_add _ _).trans (max_le h.le ?_)
  exact (W.1.valuation_le_one_iff _).2 (W.2.1 c)

theorem isValue_add {W : HPlace kb F} {f g : F} {a b : kb} (ha : IsValueAtPlace W f a)
    (hb : IsValueAtPlace W g b) : IsValueAtPlace W (f + g) (a + b) := by
  unfold IsValueAtPlace at *
  have e : f + g - algebraMap kb F (a + b) = (f - algebraMap kb F a) + (g - algebraMap kb F b) := by
    rw [map_add]; ring
  rw [e]
  exact lt_of_le_of_lt (W.1.valuation.map_add _ _) (max_lt ha hb)

theorem isval_mul {W : HPlace kb F} {f g : F} {a b : kb} (ha : IsValueAtPlace W f a)
    (hb : IsValueAtPlace W g b) : IsValueAtPlace W (f * g) (a * b) := by
  have hg := valuation_le_one_of_isVal hb
  have hcA : W.1.valuation (algebraMap kb F a) ≤ 1 := (W.1.valuation_le_one_iff _).2 (W.2.1 a)
  unfold IsValueAtPlace at *
  have e : f * g - algebraMap kb F (a * b) =
      (f - algebraMap kb F a) * g + algebraMap kb F a * (g - algebraMap kb F b) := by
    rw [map_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (W.1.valuation.map_add _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hg) ha
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hcA) hb

theorem isValue_neg {W : HPlace kb F} {f : F} {a : kb} (ha : IsValueAtPlace W f a) :
    IsValueAtPlace W (-f) (-a) := by
  unfold IsValueAtPlace at *
  have e : -f - algebraMap kb F (-a) = -(f - algebraMap kb F a) := by rw [map_neg]; ring
  rw [e, Valuation.map_neg]; exact ha

theorem isValue_sum {ι : Type*} (s : Finset ι) {W : HPlace kb F} (f : ι → F) (a : ι → kb)
    (h : ∀ i ∈ s, IsValueAtPlace W (f i) (a i)) : IsValueAtPlace W (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isVal_algebraMap W 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact isValue_add (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isVal_push_pow (s : ConstantPreservingAut₃ kb F) {Q : ℕ}
    (hQ : ∀ a : kb, s.σ (algebraMap kb F a) = algebraMap kb F a ^ Q) {W : HPlace kb F} {f : F}
    {c : kb} (h : IsValueAtPlace W f c) : IsValueAtPlace (HPlace.push s W) (s.σ f) (c ^ Q) := by
  unfold IsValueAtPlace at *
  have e : s.σ f - algebraMap kb F (c ^ Q) = s.σ (f - algebraMap kb F c) := by
    rw [map_sub, hQ, map_pow]
  rw [e]
  have h2 := (HPlace.push_lt_iff s W (s.σ (f - algebraMap kb F c)) 1).2 (by simpa using h)
  simpa using h2

theorem isVal_push_iterate_pow (s : ConstantPreservingAut₃ kb F) {Q : ℕ}
    (hQ : ∀ a : kb, s.σ (algebraMap kb F a) = algebraMap kb F a ^ Q) (j : ℕ) {W : HPlace kb F}
    {f : F} {c : kb} (h : IsValueAtPlace W f c) :
    IsValueAtPlace ((HPlace.push s)^[j] W) ((⇑s.σ)^[j] f) (c ^ (Q ^ j)) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ, pow_mul]
    exact isVal_push_pow s hQ ih

theorem iter_const_mul (s : ConstantPreservingAut₃ kb F) {Q : ℕ}
    (hQ : ∀ a : kb, s.σ (algebraMap kb F a) = algebraMap kb F a ^ Q) (j : ℕ) (a : kb) (h : F) :
    (⇑s.σ)^[j] (algebraMap kb F a * h) = algebraMap kb F (a ^ (Q ^ j)) * (⇑s.σ)^[j] h := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_mul, hQ, ← map_pow,
      ← pow_mul, ← pow_succ]

theorem unif_pos {W : HPlace kb F} {t : F} (ht : IsUnif W t) : 0 < W.1.valuation t :=
  lt_of_le_of_ne zero_le (Voc_unif_ne_zero W ht).symm

theorem zpow_unif_le_iff {W : HPlace kb F} {t : F} (ht : IsUnif W t) (m n : ℤ) :
    W.1.valuation t ^ m ≤ W.1.valuation t ^ n ↔ n ≤ m :=
  zpow_le_zpow_iff_right_of_lt_one₀ (unif_pos ht) ht.1

theorem zpow_unif_inj {W : HPlace kb F} {t : F} (ht : IsUnif W t) {m n : ℤ}
    (h : W.1.valuation t ^ m = W.1.valuation t ^ n) : m = n :=
  le_antisymm ((zpow_unif_le_iff ht n m).1 h.ge) ((zpow_unif_le_iff ht m n).1 h.le)

theorem div_unique (hu : ∀ V : HPlace kb F, ∃ t : F, IsUnif V t) {f : F} {D D' : HDiv kb F}
    (h : IsDivOf kb F f D) (h' : IsDivOf kb F f D') : D = D' := by
  ext V
  obtain ⟨t, ht⟩ := hu V
  exact zpow_unif_inj ht ((h V t ht).symm.trans (h' V t ht))

theorem inL_iff_neg_le_of_isDivOf (hu : ∀ V : HPlace kb F, ∃ t : F, IsUnif V t) {f : F} {D : HDiv kb F}
    (h : IsDivOf kb F f D) (X : HDiv kb F) : InL X f ↔ ∀ V, -X V ≤ D V := by
  constructor
  · intro hX V
    obtain ⟨t, ht⟩ := hu V
    have := hX V t ht
    rw [h V t ht] at this
    exact (zpow_unif_le_iff ht _ _).1 this
  · intro hX V t ht
    rw [h V t ht]
    exact (zpow_unif_le_iff ht _ _).2 (hX V)

theorem const_of_div_zero (hL0 : Module.finrank kb (LSp (0 : HDiv kb F)) = 1)
    (hu : ∀ V : HPlace kb F, ∃ t : F, IsUnif V t) {f : F} (h : IsDivOf kb F f 0) :
    ∃ c : kb, f = algebraMap kb F c := by
  have hf : f ∈ LSp (0 : HDiv kb F) :=
    mem_of_InL ((inL_iff_neg_le_of_isDivOf hu h 0).2 fun V => by simp)
  have h1 : (1 : F) ∈ LSp (0 : HDiv kb F) :=
    mem_of_InL ((inL_iff_neg_le_of_isDivOf hu (f := 1) (D := 0) (fun V t _ => by simp) 0).2
      fun V => by simp)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨1, h1⟩ : LSp (0 : HDiv kb F))
    (by intro h; exact one_ne_zero (congrArg Subtype.val h))).1 hL0 ⟨f, hf⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [SetLike.val_smul, Algebra.smul_def, mul_one] at this
  exact this.symm

end ResidueValueDivisor
end G
end PadicSections
