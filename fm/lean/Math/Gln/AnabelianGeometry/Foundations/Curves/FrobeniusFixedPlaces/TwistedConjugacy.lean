import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.Defs

noncomputable section

namespace PadicSections
namespace G
namespace TwistedConjugacySolutions

open FiniteLevelTraceDefs

section Abs

variable {G : Type} [Group G] (β : G ≃* G)

theorem card_sol (a b : G) (c0 : G) (h0 : c0 * a * (β c0)⁻¹ = b) :
    Nat.card {c : G // c * a * (β c)⁻¹ = b} = Nat.card {h : G // h * b * (β h)⁻¹ = b} := by
  subst h0
  refine Nat.card_congr
    { toFun := fun c => ⟨c.1 * c0⁻¹, ?_⟩
      invFun := fun h => ⟨h.1 * c0, ?_⟩
      left_inv := fun c => by ext; simp
      right_inv := fun h => by ext; simp }
  · have := c.2
    rw [map_mul, map_inv]
    calc c.1 * c0⁻¹ * (c0 * a * (β c0)⁻¹) * ((β c.1) * (β c0)⁻¹)⁻¹
        = c.1 * a * (β c.1)⁻¹ := by group
      _ = c0 * a * (β c0)⁻¹ := this
  · have := h.2
    rw [map_mul]
    calc h.1 * c0 * a * (β h.1 * β c0)⁻¹ = h.1 * (c0 * a * (β c0)⁻¹) * (β h.1)⁻¹ := by group
      _ = c0 * a * (β c0)⁻¹ := this

end Abs

variable {D : Type} [Group D] (α : D ≃* D) (U : Subgroup D)

theorem map_eq (hS : Stable α U) : U.map α.toMonoidHom = U := by
  ext x
  rw [Subgroup.mem_map_equiv, hS (α.symm x), MulEquiv.apply_symm_apply]

variable [U.Normal]

def qa (hS : Stable α U) : D ⧸ U ≃* D ⧸ U := QuotientGroup.congr U U α (map_eq α U hS)

theorem qa_quotient_mk (hS : Stable α U) (d : D) : qa α U hS (d : D ⧸ U) = ((α d : D) : D ⧸ U) := by
  simp [qa]
  rfl

theorem cond_iff (hS : Stable α U) (g h : D) :
    g⁻¹ * (h * g * (α h)⁻¹) ∈ U ↔
      (h : D ⧸ U) * (g : D ⧸ U) * (qa α U hS (h : D ⧸ U))⁻¹ = (g : D ⧸ U) := by
  rw [qa_quotient_mk, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, eq_comm,
    QuotientGroup.eq]

theorem twistedCentralizerCard_eq (hS : Stable α U) (g : D) :
    twistedCentralizerCard α U g = Nat.card {h : D ⧸ U //
      h * (g : D ⧸ U) * (qa α U hS h)⁻¹ = (g : D ⧸ U)} := by
  unfold twistedCentralizerCard
  refine Nat.card_congr (Equiv.subtypeEquivRight fun h => ?_)
  induction h using QuotientGroup.induction_on with
  | H h0 =>
    constructor
    · rintro ⟨h', hh', hc⟩
      rw [← hh']
      exact (cond_iff α U hS g h').1 hc
    · intro hc
      exact ⟨h0, rfl, (cond_iff α U hS g h0).2 hc⟩

theorem twSim_iff (hS : Stable α U) (gx g : D) :
    TwSim α U gx g ↔ ∃ c : D ⧸ U, c * (gx : D ⧸ U) * (qa α U hS c)⁻¹ = (g : D ⧸ U) := by
  unfold TwSim
  constructor
  · rintro ⟨h, hh⟩
    refine ⟨h, ?_⟩
    rw [qa_quotient_mk, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, eq_comm,
      QuotientGroup.eq]
    exact hh
  · rintro ⟨c, hc⟩
    induction c using QuotientGroup.induction_on with
    | H h =>
      refine ⟨h, ?_⟩
      rw [qa_quotient_mk, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, eq_comm,
        QuotientGroup.eq] at hc
      exact hc

open Classical in
theorem card_sol_tw (hS : Stable α U) (gx g : D) :
    Nat.card {c : D ⧸ U // c * (gx : D ⧸ U) * (qa α U hS c)⁻¹ = (g : D ⧸ U)} =
      if TwSim α U gx g then twistedCentralizerCard α U g else 0 := by
  classical
  split_ifs with h
  · obtain ⟨c0, hc0⟩ := (twSim_iff α U hS gx g).1 h
    rw [card_sol (qa α U hS) _ _ c0 hc0, twistedCentralizerCard_eq α U hS]
  · rw [Nat.card_eq_zero]
    left
    constructor
    rintro ⟨c, hc⟩
    exact h ((twSim_iff α U hS gx g).2 ⟨c, hc⟩)

end TwistedConjugacySolutions
end G
end PadicSections
