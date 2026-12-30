import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.IdempotentOnDivisors

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section A

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem dlog_mul₂ {C : Cv k Ω} (Δ : CoordinateDerivation₂ C) {f g : C.F} (hf : f ≠ 0) (hg : g ≠ 0) :
    Δ.dl (f * g) = Δ.dl f + Δ.dl g := by
  simp only [CoordinateDerivation₂.dl, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem dlog_inv₃ {C : Cv k Ω} (Δ : CoordinateDerivation₂ C) {f : C.F} (hf : f ≠ 0) : Δ.dl f⁻¹ = -Δ.dl f := by
  simp only [CoordinateDerivation₂.dl, Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem dlog_pow₂ {C : Cv k Ω} (Δ : CoordinateDerivation₂ C) {f : C.F} (hf : f ≠ 0) (m : ℕ) :
    Δ.dl (f ^ m) = (m : C.F) * Δ.dl f := by
  induction m with
  | zero => simp [CoordinateDerivation₂.dl]
  | succ m ih =>
    rw [pow_succ, dlog_mul₂ Δ (pow_ne_zero _ hf) hf, ih]
    push_cast; ring

theorem dlog_zpow₃ {C : Cv k Ω} (Δ : CoordinateDerivation₂ C) {f : C.F} (hf : f ≠ 0) (n : ℤ) :
    Δ.dl (f ^ n) = (n : C.F) * Δ.dl f := by
  rcases n with m | m
  · simpa using dlog_pow₂ Δ hf m
  · rw [zpow_negSucc, dlog_inv₃ Δ (pow_ne_zero _ hf), dlog_pow₂ Δ hf]
    push_cast [Int.negSucc_eq]; ring

theorem dlog_prod_zpow₂ {C : Cv k Ω} (Δ : CoordinateDerivation₂ C) {ι : Type} (s : Finset ι) (g : ι → C.F) (n : ι → ℤ)
    (hg : ∀ x, g x ≠ 0) : Δ.dl (∏ x ∈ s, g x ^ n x) = ∑ x ∈ s, (n x : C.F) * Δ.dl (g x) := by
  induction s using Finset.induction_on with
  | empty => simp [CoordinateDerivation₂.dl]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx,
      dlog_mul₂ Δ (zpow_ne_zero _ (hg x)) (Finset.prod_ne_zero_iff.mpr (fun y _ => zpow_ne_zero _ (hg y))),
      dlog_zpow₃ Δ (hg x), ih]

theorem dlog_algebraMap {C : Cv k Ω} (Δ : CoordinateDerivation₂ C) (c : Ω) : Δ.dl (algebraMap Ω C.F c) = 0 := by
  simp [CoordinateDerivation₂.dl, Derivation.map_algebraMap]

end A

end PadicSections.G.Mv
