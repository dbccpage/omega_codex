import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G

open B

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem valuation_pos_of_isUnif₂ (V : HPlace K F) {t : F} (ht : IsUnif V t) : 0 < V.1.valuation t :=
  zero_lt_iff.2 (Voc_unif_ne_zero V ht)

theorem valuation_eq_of_isUnif₁₉ (V : HPlace K F) {s t : F} (hs : IsUnif V s) (ht : IsUnif V t) :
    V.1.valuation s = V.1.valuation t :=
  le_antisymm (ht.2 s hs.1) (hs.2 t ht.1)

theorem valuation_const_le_one₂ (V : HPlace K F) (c : K) : V.1.valuation (algebraMap K F c) ≤ 1 :=
  (V.1.valuation_le_one_iff _).2 (V.2.1 c)

theorem inL_add₃ {D : HDiv K F} {f g : F} (hf : InL D f) (hg : InL D g) : InL D (f + g) :=
  fun V t ht => (V.1.valuation.map_add f g).trans (max_le (hf V t ht) (hg V t ht))

theorem inL_smul {D : HDiv K F} (c : K) {f : F} (hf : InL D f) : InL D (c • f) := by
  intro V t ht
  rw [Algebra.smul_def, map_mul]
  exact (mul_le_of_le_one_left' (valuation_const_le_one₂ V c)).trans (hf V t ht)

theorem inL_zero (D : HDiv K F) : InL D 0 := fun V t ht => by simp

theorem mem_riemannRochSpace_iff_inL₆ {D : HDiv K F} {f : F} : f ∈ LSp D ↔ InL D f := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact inL_zero D
    | add x y _ _ hx hy => exact inL_add₃ hx hy
    | smul c x _ hx => exact inL_smul c hx
  · intro h
    exact Submodule.subset_span h

theorem riemannRochSpace_mono₅ {D D' : HDiv K F} (h : D ≤ D') : LSp D ≤ LSp D' := by
  intro f hf
  rw [mem_riemannRochSpace_iff_inL₆] at hf ⊢
  intro V t ht
  have hV : D V ≤ D' V := h V
  exact (hf V t ht).trans
    (zpow_le_zpow_right_of_le_one₀ (valuation_pos_of_isUnif₂ V ht) ht.1.le (by omega))

theorem valuation_le_zpow_succ_of_lt_zpow (P : HPlace K F) {t : F} (ht : IsUnif P t) (a : F) (k : ℤ)
    (h : P.1.valuation a < P.1.valuation t ^ k) : P.1.valuation a ≤ P.1.valuation t ^ (k + 1) := by
  have hne : P.1.valuation t ≠ 0 := Voc_unif_ne_zero P ht
  have h1 : P.1.valuation (a * t ^ (-k)) < 1 := by
    rw [map_mul, map_zpow₀]
    calc P.1.valuation a * P.1.valuation t ^ (-k)
        < P.1.valuation t ^ k * P.1.valuation t ^ (-k) := mul_lt_mul_of_pos_right h (zpow_pos (zero_lt_iff.2 hne) _)
      _ = 1 := by rw [← zpow_add₀ hne]; simp
  have h2 := ht.2 _ h1
  rw [map_mul, map_zpow₀] at h2
  calc P.1.valuation a = (P.1.valuation a * P.1.valuation t ^ (-k)) * P.1.valuation t ^ k := by
        rw [mul_assoc, ← zpow_add₀ hne]; simp
    _ ≤ P.1.valuation t * P.1.valuation t ^ k := mul_le_mul_left h2 _
    _ = P.1.valuation t ^ (k + 1) := by rw [zpow_add₀ hne, zpow_one, mul_comm]

theorem inL_add_single_sub_one_of_valuation_lt {D : HDiv K F} {P : HPlace K F} {t : F} (ht : IsUnif P t) {n : ℤ} {f : F}
    (hf : InL (D + Finsupp.single P n) f)
    (hlt : P.1.valuation f < P.1.valuation t ^ (-(D P + n))) :
    InL (D + Finsupp.single P (n - 1)) f := by
  classical
  intro V s hs
  by_cases hV : V = P
  · subst hV
    rw [valuation_eq_of_isUnif₁₉ V hs ht]
    have := valuation_le_zpow_succ_of_lt_zpow V ht f _ hlt
    have e : -((D + Finsupp.single V (n - 1)) V) = -(D V + n) + 1 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same]; ring
    rw [e]; exact this
  · have := hf V s hs
    have e1 : (D + Finsupp.single P n) V = D V := by
      simp [Ne.symm hV]
    have e2 : (D + Finsupp.single P (n - 1)) V = D V := by
      simp [Ne.symm hV]
    rw [e2]; rw [e1] at this; exact this

end G
end PadicSections
