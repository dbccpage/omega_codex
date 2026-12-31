import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.PadicHoms
import Mathlib.Tactic.Group

namespace AbsoluteGrothendieck.UniformWeights.Core
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

def conjugationNorm (x : F) (l : F → ℤ_[p]) : F → ℤ_[p] := fun y => ∑ j ∈ Finset.range p, l (x ^ j * y * (x ^ j)⁻¹)
def co_D (x : F) (l : F → ℤ_[p]) : F → ℤ_[p] := fun y => l (x * y * x⁻¹) - l y
def conjugationDifferenceMod (x : F) (f : F → ZMod p) : F → ZMod p := fun y => f (x * y * x⁻¹) - f y

theorem co_D_hom {W N : Subgroup F} (hWn : ∀ t y, t * y * t⁻¹ ∈ W ↔ y ∈ W)
    (hNn : ∀ t y, y ∈ N → t * y * t⁻¹ ∈ N) {l : F → ℤ_[p]} (hl : IsContinuousHomKilling p W N l) (x : F) : IsContinuousHomKilling p W N (co_D p x l) := by
  have hc : Continuous fun y : F => x * y * x⁻¹ := (continuous_const.mul continuous_id).mul continuous_const
  refine ⟨⟨(hl.1.1.comp hc.continuousOn (fun y hy => (hWn x y).2 hy)).sub hl.1.1, fun y hy z hz => ?_⟩, fun y hy => ?_⟩
  · simp only [co_D]
    have e : x * (y * z) * x⁻¹ = (x * y * x⁻¹) * (x * z * x⁻¹) := by group
    rw [e, hl.1.2 _ ((hWn x y).2 hy) _ ((hWn x z).2 hz), hl.1.2 _ hy _ hz]; ring
  · simp only [co_D, hl.2 _ (hNn x y hy), hl.2 _ hy, sub_self]

theorem co_conj_pow (x y : F) (j : ℕ) : x ^ j * (x * y * x⁻¹) * (x ^ j)⁻¹ = x ^ (j + 1) * y * (x ^ (j + 1))⁻¹ := by
  group

theorem co_conj_pow' (x y : F) (j : ℕ) : x * (x ^ j * y * (x ^ j)⁻¹) * x⁻¹ = x ^ (j + 1) * y * (x ^ (j + 1))⁻¹ := by
  group

theorem conjugationNorm_conj {W : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p W l) {x : F} (hxp : x ^ p ∈ W) {y : F}
    (hy : y ∈ W) : conjugationNorm p x l (x * y * x⁻¹) = conjugationNorm p x l y := by
  simp only [conjugationNorm, co_conj_pow]
  have h := Finset.sum_range_succ' (fun j => l (x ^ j * y * (x ^ j)⁻¹)) p
  rw [Finset.sum_range_succ] at h
  simp only [pow_zero, one_mul, inv_one, mul_one] at h
  rw [co_hom_conj p hl hxp hy] at h
  linear_combination h.symm

theorem conjugationNorm_difference {W : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p W l) {x : F} (hxp : x ^ p ∈ W) {y : F}
    (hy : y ∈ W) : conjugationNorm p x (co_D p x l) y = 0 := by
  have h := conjugationNorm_conj p hl hxp hy
  simp only [conjugationNorm, co_D, Finset.sum_sub_distrib, co_conj_pow'] at h ⊢
  simp only [co_conj_pow] at h
  rw [h, sub_self]

theorem conjugationNorm_of_fixed {W : Subgroup F} {l : F → ℤ_[p]} (hWn : ∀ t y, t * y * t⁻¹ ∈ W ↔ y ∈ W) {x : F}
    (hfix : ∀ y ∈ W, l (x * y * x⁻¹) = l y) {y : F} (hy : y ∈ W) : conjugationNorm p x l y = p * l y := by
  have hj : ∀ j : ℕ, l (x ^ j * y * (x ^ j)⁻¹) = l y := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← co_conj_pow', hfix _ ((hWn _ _).2 hy), ih]
  simp only [conjugationNorm, hj, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem co_red_D (x : F) (l : F → ℤ_[p]) :
    (fun y => PadicInt.toZMod (co_D p x l y)) = conjugationDifferenceMod p x (fun y => PadicInt.toZMod (l y)) := by
  funext y; simp [co_D, conjugationDifferenceMod, map_sub]

theorem co_red_iter (x : F) (l : F → ℤ_[p]) (k : ℕ) :
    (fun y => PadicInt.toZMod ((co_D p x)^[k] l y)) = (conjugationDifferenceMod p x)^[k] (fun y => PadicInt.toZMod (l y)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, co_red_D]

end

end
end AbsoluteGrothendieck.UniformWeights.Core
