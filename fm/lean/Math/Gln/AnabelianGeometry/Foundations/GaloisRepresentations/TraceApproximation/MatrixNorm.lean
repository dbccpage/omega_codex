import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def entriesNormLe {l : ℕ} [Fact l.Prime] (r : ℝ) (X : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)) : Prop :=
  ∀ i j, ‖X i j‖ ≤ r

def entriesNormLt {l : ℕ} [Fact l.Prime] (r : ℝ) (X : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)) : Prop :=
  ∀ i j, ‖X i j‖ < r

variable {l : ℕ} [Fact l.Prime]

theorem ellAdicAlgClosure_norm_add_le {r : ℝ} {x y : EllAdicAlgClosure l} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem ellAdicAlgClosure_norm_add_lt {r : ℝ} {x y : EllAdicAlgClosure l} (hx : ‖x‖ < r) (hy : ‖y‖ < r) : ‖x + y‖ < r :=
  (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)

theorem entriesNormLe_mul₅ {a b : ℝ} {X Y : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)} (hX : entriesNormLe a X)
    (hY : entriesNormLe b Y) : entriesNormLe (a * b) (X * Y) := by
  intro i j
  have ha : 0 ≤ a := (norm_nonneg _).trans (hX 0 0)
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  refine ellAdicAlgClosure_norm_add_le ?_ ?_ <;> rw [norm_mul] <;>
    exact mul_le_mul (hX _ _) (hY _ _) (norm_nonneg _) ha

theorem entriesNormLt_mul_left {r : ℝ} {X Y : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)} (hX : entriesNormLe 1 X)
    (hY : entriesNormLt r Y) : entriesNormLt r (X * Y) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  refine ellAdicAlgClosure_norm_add_lt ?_ ?_ <;> rw [norm_mul] <;>
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hX _ _)) (hY _ _)

theorem entriesNormLt_mul_right {r : ℝ} {X Y : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)} (hY : entriesNormLt r Y)
    (hX : entriesNormLe 1 X) : entriesNormLt r (Y * X) := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  refine ellAdicAlgClosure_norm_add_lt ?_ ?_ <;> rw [norm_mul] <;>
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hX _ _)) (hY _ _)

theorem entriesNormLt_add {r : ℝ} {X Y : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)} (hX : entriesNormLt r X)
    (hY : entriesNormLt r Y) : entriesNormLt r (X + Y) := fun i j => ellAdicAlgClosure_norm_add_lt (hX i j) (hY i j)

theorem entriesNormLe_add₅ {r : ℝ} {X Y : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)} (hX : entriesNormLe r X)
    (hY : entriesNormLe r Y) : entriesNormLe r (X + Y) := fun i j => ellAdicAlgClosure_norm_add_le (hX i j) (hY i j)

theorem entriesNormLt_neg {r : ℝ} {X : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)} (hX : entriesNormLt r X) :
    entriesNormLt r (-X) := fun i j => by rw [Matrix.neg_apply, norm_neg]; exact hX i j

theorem entriesNormLe_mono₅ {r s : ℝ} (h : r ≤ s) {X : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)} (hX : entriesNormLe r X) :
    entriesNormLe s X := fun i j => (hX i j).trans h

theorem entriesNormLe_one₅ : entriesNormLe 1 (1 : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)) := by
  intro i j
  rw [Matrix.one_apply]
  split_ifs <;> simp

theorem entriesNormLe_of_sub {r : ℝ} (hr : r ≤ 1) {X : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)}
    (h : entriesNormLe r (X - 1)) : entriesNormLe 1 X := by
  have : X = (X - 1) + 1 := by abel
  rw [this]
  exact entriesNormLe_add₅ (entriesNormLe_mono₅ hr h) entriesNormLe_one₅

theorem entriesNormLt_of_le {r s : ℝ} (h : r < s) {X : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)}
    (hX : entriesNormLe r X) : entriesNormLt s X := fun i j => (hX i j).trans_lt h

theorem ellAdicAlgClosure_norm_ell_eq_inv : ‖(l : EllAdicAlgClosure l)‖ = (l : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[l] (EllAdicAlgClosure l)), norm_algebraMap', Padic.norm_p]

theorem ellAdicAlgClosure_norm_ell_pos : 0 < ‖(l : EllAdicAlgClosure l)‖ := by
  rw [ellAdicAlgClosure_norm_ell_eq_inv]; exact inv_pos.2 (Nat.cast_pos.2 (Fact.out : l.Prime).pos)

theorem ellAdicAlgClosure_norm_ell_lt_one : ‖(l : EllAdicAlgClosure l)‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[l] (EllAdicAlgClosure l)), norm_algebraMap']; exact Padic.norm_p_lt_one

theorem ellAdicAlgClosure_norm_ell_le_norm_two : ‖(l : EllAdicAlgClosure l)‖ ≤ ‖(2 : EllAdicAlgClosure l)‖ := by
  have h2 : (2 : EllAdicAlgClosure l) = algebraMap ℚ_[l] (EllAdicAlgClosure l) ((2 : ℕ) : ℚ_[l]) := by rw [map_natCast, Nat.cast_ofNat]
  rw [h2, norm_algebraMap', ← map_natCast (algebraMap ℚ_[l] (EllAdicAlgClosure l)), norm_algebraMap']
  by_cases hl : l = 2
  · subst hl; rfl
  · have hnd : ¬ l ∣ 2 := by
      intro hd
      exact hl ((Nat.prime_dvd_prime_iff_eq (Fact.out : l.Prime) Nat.prime_two).1 hd)
    have : ¬ ‖((2 : ℕ) : ℚ_[l])‖ < 1 := by rw [Padic.norm_natCast_lt_one_iff]; exact hnd
    push Not at this
    exact Padic.norm_p_lt_one.le.trans this

end FunctionFieldLFunctionRoots
end G
end PadicSections
