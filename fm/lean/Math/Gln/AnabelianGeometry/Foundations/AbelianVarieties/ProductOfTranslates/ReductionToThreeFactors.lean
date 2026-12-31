import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ProductOfTranslates.ThreeFactors

noncomputable section

open Classical

namespace PadicSections.G.ReductionToThreeFactors

open PadicSections.G.AvoidingZeros

variable {M Ω : Type} [AddCommGroup M] [Field Ω]

theorem exists_three_factor_relation {f : M → Ω} (hA : TranslatesAvoidZeros f) {r : ℕ} (hr : 3 ≤ r) {a : Ω} (ha : a ≠ 0) (X Y : M)
    (hP : ∀ B : Fin r → M, ∑ i, B i = 0 → ∏ i, f (Y + B i) = a * ∏ i, f (X + B i)) :
    ∃ (c : M) (b : Ω), b ≠ 0 ∧ H3 f (Y - X) c b := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 3 := ⟨r - 3, by omega⟩
  obtain ⟨W, hW⟩ := hA {0, Y - X}
  have w0 := (hW 0 (by simp)).1
  rw [add_zero] at w0
  have wt := (hW (Y - X) (by simp)).1
  refine ⟨(m + 3) • X - m • W, a * f W ^ m / f (W + (Y - X)) ^ m,
    div_ne_zero (mul_ne_zero ha (pow_ne_zero _ w0)) (pow_ne_zero _ wt), ?_⟩
  intro U V W' hs
  let Uv : Fin (m + 3) → M := Fin.cons U (Fin.cons V (Fin.cons W' fun _ : Fin m => W))
  have hsum : ∑ i, (Uv i - X) = 0 := by
    rw [Finset.sum_sub_distrib]
    simp only [Uv, Fin.sum_cons, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hc : (m + 3) • X = U + V + W' + m • W := by rw [hs]; abel
    rw [sub_eq_zero, hc]; abel
  have e := hP (fun i => Uv i - X) hsum
  have e1 : ∀ i, Y + (Uv i - X) = Uv i + (Y - X) := fun i => by abel
  have e2 : ∀ i, X + (Uv i - X) = Uv i := fun i => by abel
  simp only [e1, e2] at e
  simp only [Uv, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at e
  have q := pow_ne_zero m wt
  rw [div_mul_eq_mul_div, eq_div_iff q]
  calc f (U + (Y - X)) * f (V + (Y - X)) * f (W' + (Y - X)) * f (W + (Y - X)) ^ m
      = f (U + (Y - X)) * (f (V + (Y - X)) * (f (W' + (Y - X)) * f (W + (Y - X)) ^ m)) := by ring
    _ = a * (f U * (f V * (f W' * f W ^ m))) := e
    _ = _ := by ring

end PadicSections.G.ReductionToThreeFactors
