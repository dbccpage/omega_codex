import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusOnClasses.Statement
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.ComparisonBijective
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
section FrA
variable {r : ℕ} {O B K : Type} [NormedCommRing O] [NormedField B] [NormedCommRing K] {D : PolarGapData r O}

theorem coeff_of_eq_of_bounded_of_tendsto (C : PolarGapLaurentChart D B K) (f : LaurentCoefficientFamily r B) (hb : ∃ M : ℝ, ∀ j i, ‖f j i‖ ≤ M) (ht : ∀ j, Tendsto (f j) atBot (nhds 0)) :
    C.co (C.of f) = f := by
  have h : ∃ x, C.co x = f := (C.rg f).2 ⟨hb, ht⟩
  exact epsilon_spec h

theorem eq_of_coeff_eq₂ (C : PolarGapLaurentChart D B K) {x y : K} (h : C.co x = C.co y) : x = y := by
  have h0 : ‖x - y‖ ≤ 0 := by
    refine (C.nr (x - y) 0 le_rfl).2 fun j i => ?_
    rw [map_sub, h, sub_self]; simp
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

theorem exists_norm_coeff_le₂ (C : PolarGapLaurentChart D B K) (x : K) : ∃ M : ℝ, ∀ j i, ‖C.co x j i‖ ≤ M :=
  ((C.rg (C.co x)).1 ⟨x, rfl⟩).1

theorem tendsto_coeff_atBot_zero (C : PolarGapLaurentChart D B K) (x : K) : ∀ j, Tendsto (C.co x j) atBot (nhds 0) :=
  ((C.rg (C.co x)).1 ⟨x, rfl⟩).2

variable (φ : B →+* B) (q : ℕ)

def CoefficientwiseMap (C : PolarGapLaurentChart D B K) (x : K) : K := C.of fun j i => φ (C.co x j i)

theorem coeff_coefficientwiseMap₂ (C : PolarGapLaurentChart D B K) (hc : Continuous φ) (hn : ∀ c, ‖φ c‖ = ‖c‖ ^ q) (x : K) :
    C.co (CoefficientwiseMap φ C x) = fun j i => φ (C.co x j i) := by
  refine coeff_of_eq_of_bounded_of_tendsto C _ ?_ ?_
  · obtain ⟨M, hM⟩ := exists_norm_coeff_le₂ C x
    refine ⟨M ^ q, fun j i => ?_⟩
    rw [hn]; exact pow_le_pow_left₀ (norm_nonneg _) (hM j i) q
  · intro j
    have h := (hc.tendsto 0).comp (tendsto_coeff_atBot_zero C x j)
    rw [map_zero] at h
    exact h
end FrA

section FrB
variable {r : ℕ} {O B K : Type} [NormedCommRing O] [NormedField B] [NormedCommRing K] {D : PolarGapData r O}
variable (φ : B →+* B) (q : ℕ) (C : PolarGapLaurentChart D B K) (hc : Continuous φ) (hn : ∀ c, ‖φ c‖ = ‖c‖ ^ q)
include hc hn

theorem coefficientwiseMap_add (x y : K) : CoefficientwiseMap φ C (x + y) = CoefficientwiseMap φ C x + CoefficientwiseMap φ C y := by
  apply eq_of_coeff_eq₂ C
  rw [map_add, coeff_coefficientwiseMap₂ φ q C hc hn, coeff_coefficientwiseMap₂ φ q C hc hn, coeff_coefficientwiseMap₂ φ q C hc hn]
  funext j i; simp [map_add]

theorem coefficientwiseMap_mul (x y : K) : CoefficientwiseMap φ C (x * y) = CoefficientwiseMap φ C x * CoefficientwiseMap φ C y := by
  apply eq_of_coeff_eq₂ C
  funext j n
  have h1 := C.mu (CoefficientwiseMap φ C x) (CoefficientwiseMap φ C y) j n
  have h2 := (C.mu x y j n).map φ hc
  rw [coeff_coefficientwiseMap₂ φ q C hc hn, coeff_coefficientwiseMap₂ φ q C hc hn] at h1
  rw [coeff_coefficientwiseMap₂ φ q C hc hn]
  refine HasSum.unique ?_ h1
  convert h2 using 1
  funext i; simp [map_mul]

theorem coefficientwiseMap_one : CoefficientwiseMap φ C 1 = 1 := by
  apply eq_of_coeff_eq₂ C
  rw [coeff_coefficientwiseMap₂ φ q C hc hn]
  funext j i
  simp only [coeff_one_eq_ite]
  split_ifs <;> simp

def CoefficientwiseRingHom : K →+* K where
  toFun := CoefficientwiseMap φ C
  map_one' := coefficientwiseMap_one φ q C hc hn
  map_mul' := coefficientwiseMap_mul φ q C hc hn
  map_zero' := by
    have h := coefficientwiseMap_add φ q C hc hn 0 0
    simp only [add_zero] at h
    exact left_eq_add.1 h
  map_add' := coefficientwiseMap_add φ q C hc hn

theorem norm_coefficientwiseMap_le_pow (x : K) : ‖CoefficientwiseMap φ C x‖ ≤ ‖x‖ ^ q := by
  refine (C.nr _ _ (pow_nonneg (norm_nonneg _) q)).2 fun j i => ?_
  rw [coeff_coefficientwiseMap₂ φ q C hc hn, hn]
  exact pow_le_pow_left₀ (norm_nonneg _) ((C.nr x ‖x‖ (norm_nonneg _)).1 le_rfl j i) q
end FrB
end PadicSections.G.LocalCurveModels
