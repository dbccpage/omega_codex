import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.Statement
import Gln.AnabelianGeometry.Foundations.Curves.TorsionFaithful.ReductionToPrimeOrder

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem ringEquiv_pow_apply_eq_iterate₃ (σ : F ≃+* F) (n : ℕ) (y : F) : (σ ^ n) y = σ^[n] y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Function.iterate_succ_apply', ← ih]
    rfl

theorem finrank_autFixedField_eq_prime (s : ConstantPreservingAut₃ k F) (hs : e2OverK s) (r : ℕ) (hr : r.Prime)
    (hsr : ∀ y : F, (e2PowK s r).σ y = y) (hne : ∃ y : F, s.σ y ≠ y) :
    Module.finrank (autFixedField₂ s hs) F = r := by
  have : Fact r.Prime := ⟨hr⟩
  set G := Subgroup.zpowers s.σ with hG
  have hpow : s.σ ^ r = 1 := by
    ext y
    rw [ringEquiv_pow_apply_eq_iterate₃, ← e2PowK_apply, hsr]; rfl
  have hne1 : s.σ ≠ 1 := by
    obtain ⟨y, hy⟩ := hne
    intro h; apply hy; rw [h]; rfl
  have hord : orderOf s.σ = r := orderOf_eq_prime hpow hne1
  have hfin : IsOfFinOrder s.σ := by
    rw [← orderOf_pos_iff, hord]; exact hr.pos
  have : Finite G := hfin.finite_zpowers
  let _ : Fintype G := Fintype.ofFinite G
  have hcard : Fintype.card G = r := by
    rw [Fintype.card_eq_nat_card, hG, Nat.card_zpowers, hord]
  have hmem : ∀ y : F, y ∈ FixedPoints.subfield G F ↔ s.σ y = y := by
    intro y
    constructor
    · intro h
      exact h ⟨s.σ, Subgroup.mem_zpowers _⟩
    · intro h g
      have hle : G ≤ MulAction.stabilizer (F ≃+* F) y :=
        Subgroup.zpowers_le.2 (MulAction.mem_stabilizer_iff.2 h)
      exact MulAction.mem_stabilizer_iff.1 (hle g.2)
  have h1 := FixedPoints.finrank_eq_card G F
  rw [hcard] at h1
  rw [← h1]
  symm
  let i : FixedPoints.subfield G F ≃+* autFixedField₂ s hs :=
    { toFun := fun a => ⟨a.1, (hmem a.1).1 a.2⟩
      invFun := fun a => ⟨a.1, (hmem a.1).2 a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl F) (by ext; rfl)

end G
end PadicSections
