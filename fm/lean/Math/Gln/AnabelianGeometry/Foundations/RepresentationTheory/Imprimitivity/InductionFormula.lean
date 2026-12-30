import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Defs

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Classical in
theorem inducedClassFunction_eq_sum_cosets {G : Type} [Group G] [Finite G] (K : Subgroup G) [Fintype (G ⧸ K)]
    (φ : K → ℂ) (hφ : ∀ a b : K, φ (b⁻¹ * a * b) = φ a) (g : G) :
    inducedClassFunction₂ K φ g = ∑ q : G ⧸ K,
      if h : (Quotient.out q)⁻¹ * g * Quotient.out q ∈ K then φ ⟨_, h⟩ else 0 := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype G := Fintype.ofFinite G
  unfold inducedClassFunction₂
  let e : (G ⧸ K) × K ≃ G :=
    { toFun := fun p => Quotient.out p.1 * (p.2 : G)
      invFun := fun x => ((x : G ⧸ K),
        ⟨(Quotient.out (x : G ⧸ K))⁻¹ * x, QuotientGroup.eq.mp (QuotientGroup.out_eq' _)⟩)
      left_inv := by
        intro p
        have h1 : ((Quotient.out p.1 * (p.2 : G) : G) : G ⧸ K) = p.1 := by
          rw [QuotientGroup.mk_mul_of_mem _ p.2.2, QuotientGroup.out_eq']
        ext
        · exact h1
        · simp only
          rw [h1]
          simp
      right_inv := by
        intro x
        simp }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  have key : ∀ κ : K, (if h : (e (q, κ))⁻¹ * g * e (q, κ) ∈ K then φ ⟨_, h⟩ else 0) =
      (if h : (Quotient.out q)⁻¹ * g * Quotient.out q ∈ K then φ ⟨_, h⟩ else 0) := by
    intro κ
    have hx : (e (q, κ))⁻¹ * g * e (q, κ) =
        (κ : G)⁻¹ * ((Quotient.out q)⁻¹ * g * Quotient.out q) * κ := by
      simp only [e, Equiv.coe_fn_mk]
      group
    by_cases ha : (Quotient.out q)⁻¹ * g * Quotient.out q ∈ K
    · have hb : (e (q, κ))⁻¹ * g * e (q, κ) ∈ K := by
        rw [hx]
        exact K.mul_mem (K.mul_mem (K.inv_mem κ.2) ha) κ.2
      rw [dif_pos hb, dif_pos ha, ← hφ ⟨_, ha⟩ κ]
      congr 1
      apply Subtype.ext
      exact hx
    · have hb : (e (q, κ))⁻¹ * g * e (q, κ) ∉ K := by
        rw [hx]
        intro h
        apply ha
        have := K.mul_mem (K.mul_mem κ.2 h) (K.inv_mem κ.2)
        simpa [mul_assoc] using this
      rw [dif_neg hb, dif_neg ha]
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset K)) rfl
    (fun κ (_ : κ ∈ Finset.univ) => key κ)
  refine (congrArg (fun s => (Nat.card K : ℂ)⁻¹ * s) hsum).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
  have hK0 : (Nat.card K : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [← Nat.card_eq_fintype_card, inv_mul_cancel₀ hK0, one_mul]

end GreenBrauerCharacters
end G
end PadicSections
