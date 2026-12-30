import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.EndomorphismFamilies

noncomputable section

namespace PadicSections
namespace G
namespace AdicLiftOfCompatibleSystem

open TruncatedWittModel

variable {W : Type} [CommRing W] {p : W}

theorem smod_iff (m : ℕ) (x y : W) :
    x ≡ y [SMOD ((Ideal.span {p}) ^ m • ⊤ : Submodule W W)] ↔
      Ideal.Quotient.mk (Ideal.span {p ^ m}) x = Ideal.Quotient.mk (Ideal.span {p ^ m}) y := by
  rw [SModEq.sub_mem, Ideal.Quotient.eq, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]

theorem mk_out_add (a : ∀ κ, PowerQuotientRing W p κ) (ha : ∀ κ, red W p κ (a (κ + 1)) = a κ) :
    ∀ k m, Ideal.Quotient.mk (Ideal.span {p ^ m}) (Quotient.out (a (m + k))) = a m := by
  intro k
  induction k with
  | zero => intro m; exact Quotient.out_eq _
  | succ k ih =>
    intro m
    have h1 := ih (m + 1)
    rw [show m + 1 + k = m + (k + 1) by omega] at h1
    rw [← ha m, ← h1]
    unfold red
    rw [Ideal.Quotient.factor_mk]

theorem lift (hc : IsAdicComplete (Ideal.span {p}) W) (a : ∀ κ, PowerQuotientRing W p κ)
    (ha : ∀ κ, red W p κ (a (κ + 1)) = a κ) :
    ∃ x : W, ∀ κ, Ideal.Quotient.mk (Ideal.span {p ^ κ}) x = a κ := by
  obtain ⟨L, hL⟩ := IsPrecomplete.prec hc.toIsPrecomplete
    (f := fun n => Quotient.out (a n)) (by
      intro m n hmn
      rw [smod_iff]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      rw [mk_out_add a ha k m]
      exact (Quotient.out_eq _))
  refine ⟨L, fun κ => ?_⟩
  have := (smod_iff κ _ _).1 (hL κ)
  rw [← this]
  exact Quotient.out_eq _

end AdicLiftOfCompatibleSystem
end G
end PadicSections
