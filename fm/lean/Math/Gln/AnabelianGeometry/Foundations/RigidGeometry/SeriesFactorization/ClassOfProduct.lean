import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SeriesFactorization.PointProduct
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SeriesFactorization.LinearFactors
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.Part02
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.UnitClass
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section K3b
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)

theorem coeff_chordNumerator (x y : K) (x₀ y₀ x₁ y₁ : S) (j : Fin (r + 1)) (i : ℤ) :
    C.co (ChordNumerator C x y x₀ y₀ x₁ y₁) j i = C.co x j i - (if i = 0 then x₀ else 0) -
      (x₁ - x₀) / (y₁ + y₀) * (C.co y j i + if i = 0 then y₀ else 0) := by
  unfold ChordNumerator
  rw [map_sub, map_sub, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, coeff_const_mul_shifted C.toLr, map_add,
    Pi.add_apply, Pi.add_apply, C.cs, C.cs]

theorem coeff_sub_const (x : K) (x₀ : S) (j : Fin (r + 1)) (i : ℤ) :
    C.co (x - C.c x₀) j i = C.co x j i - if i = 0 then x₀ else 0 := by
  rw [map_sub, Pi.sub_apply, Pi.sub_apply, C.cs]

theorem norm_sub_mul_eq_one [IsUltrametricDist S] {A B c : S} (hA : ‖A‖ = 1) (hB : ‖B‖ ≤ 1) (hc : ‖c‖ < 1) : ‖A - c * B‖ = 1 := by
  have h : ‖c * B‖ < 1 := by rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hB) hc
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, hA]; exact h.ne'), hA]
  exact max_eq_left (by rw [norm_neg]; exact h.le)

theorem norm_sub_sub_mul_add_le_one [IsUltrametricDist S] {A A' B B' c : S} (hA : ‖A‖ ≤ 1) (hA' : ‖A'‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    (hB' : ‖B'‖ ≤ 1) (hc : ‖c‖ < 1) : ‖A - A' - c * (B + B')‖ ≤ 1 := by
  have hs : ∀ a b : S, ‖a - b‖ ≤ max ‖a‖ ‖b‖ := fun a b => by
    rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _
  have h1 : ‖A - A'‖ ≤ 1 := (hs _ _).trans (max_le hA hA')
  have h2 : ‖c * (B + B')‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ hc.le (norm_nonneg _) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hB hB'))
  exact (hs _ _).trans (max_le h1 h2)

theorem coeff_eq_of_shiftedDiscSeries_eq (a b : K) (j : Fin (r + 1)) (M : ℕ) (ha : ∀ i < -(M : ℤ), C.co a j i = 0)
    (hb : ∀ i < -(M : ℤ), C.co b j i = 0) (h : ShiftedDiscSeries C.toLr a j M = ShiftedDiscSeries C.toLr b j M) :
    ∀ i, C.co a j i = C.co b j i := by
  intro i
  by_cases hi : i < -(M : ℤ)
  · rw [ha i hi, hb i hi]
  · have := congrArg (PowerSeries.coeff (i + M).toNat) h
    simp only [ShiftedDiscSeries, PowerSeries.coeff_mk] at this
    rwa [show (((i + M).toNat : ℕ) : ℤ) - M = i by omega] at this

theorem norm_mul_sub_one_lt_one₅ (h1 : ‖(1 : K)‖ ≤ 1) [IsUltrametricDist K] {a b : K} (ha : ‖a - 1‖ < 1) (hb : ‖b - 1‖ < 1) :
    ‖a * b - 1‖ < 1 := by
  have e : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
    (max_lt ?_ ha)) hb)
  exact lt_of_le_of_lt (norm_mul_le _ _) (by nlinarith [norm_nonneg (a - 1), norm_nonneg (b - 1)])

theorem norm_multiset_prod_sub_one_lt_one (h1 : ‖(1 : K)‖ ≤ 1) [IsUltrametricDist K] (W : Multiset K) (hW : ∀ w ∈ W, ‖w - 1‖ < 1) :
    ‖W.prod - 1‖ < 1 := by
  induction W using Multiset.induction_on with
  | empty => simp
  | cons a W ih =>
    rw [Multiset.prod_cons]
    exact norm_mul_sub_one_lt_one₅ h1 (hW a (Multiset.mem_cons_self _ _)) (ih fun w hw => hW w (Multiset.mem_cons_of_mem hw))

theorem class_multiset_prod_eq_sum (W : Multiset K) (hW : ∀ w ∈ W, ‖w - 1‖ < 1) :
    C.toCe.cl W.prod = (W.map C.toCe.cl).sum := by
  induction W using Multiset.induction_on with
  | empty =>
    simp only [Multiset.prod_zero, Multiset.map_zero, Multiset.sum_zero]
    unfold Ce.cl
    rw [dif_pos isUnit_one]
    have : (isUnit_one : IsUnit (1 : K)).unit = 1 := Units.ext rfl
    rw [this]; rfl
  | cons a W ih =>
    have hu : ∀ w ∈ a ::ₘ W, IsUnit w := fun w hw => by
      obtain ⟨v, hv, -⟩ := exists_inv_norm_le_one_of_near_one C.toCe (hW w hw)
      exact IsUnit.of_mul_eq_one _ hv
    have hP : IsUnit W.prod := by
      refine Multiset.prod_induction _ _ (fun a b ha hb => ha.mul hb) isUnit_one fun w hw => hu w (Multiset.mem_cons_of_mem hw)
    rw [Multiset.prod_cons, coverClass_mul C (hu a (Multiset.mem_cons_self _ _)) hP,
      ih fun w hw => hW w (Multiset.mem_cons_of_mem hw), Multiset.map_cons, Multiset.sum_cons]
end K3b
end PadicSections.G.LocalCurveModels
