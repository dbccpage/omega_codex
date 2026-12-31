import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem valuation_aut_lt_one_iff_of_stabilizes {C : Type} [Field C] (g : HE.GK C) (w : ValuationSubring (HE.Cl C))
    (hg : ∀ a, g a ∈ w ↔ a ∈ w) (y : HE.Cl C) :
    w.valuation (g y) < 1 ↔ w.valuation y < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₇, valuation_lt_one_iff_eq_zero_or_inv_not_mem₇, ← map_inv₀, hg, map_eq_zero]

theorem frobenius_congruence_pow {C : Type} [Field C] (g : HE.GK C) (w : ValuationSubring (HE.Cl C)) {Q : ℕ}
    (hg : ∀ a, g a ∈ w ↔ a ∈ w) (hF : ∀ a ∈ w, w.valuation (g a - a ^ Q) < 1) :
    ∀ j : ℕ, (∀ a, (g ^ j) a ∈ w ↔ a ∈ w) ∧
      ∀ a ∈ w, w.valuation ((g ^ j) a - a ^ (Q ^ j)) < 1
  | 0 => ⟨fun a => by simp, fun a _ => by simp⟩
  | j + 1 => by
    obtain ⟨h1, h2⟩ := frobenius_congruence_pow g w hg hF j
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · rw [pow_succ', AlgEquiv.mul_apply, hg, h1]
    · rw [pow_succ', AlgEquiv.mul_apply]
      have e : g ((g ^ j) a) - a ^ (Q ^ (j + 1)) =
          g ((g ^ j) a - a ^ (Q ^ j)) + (g (a ^ (Q ^ j)) - (a ^ (Q ^ j)) ^ Q) := by
        rw [map_sub, ← pow_mul, ← pow_succ]
        ring
      rw [e]
      exact Valuation.map_add_lt _ ((valuation_aut_lt_one_iff_of_stabilizes g w hg _).2 (h2 a ha))
        (hF _ (w.pow_mem ha _))

theorem exists_card_pow_eq_of_forall_pow_eq_self {L : Type} [Field L] [Finite L] (p : ℕ) [Fact p.Prime] [CharP L p] (m : ℕ)
    (h : ∀ z : L, z ^ (p ^ m) = z) : ∃ k : ℕ, Nat.card L ^ k = p ^ m := by
  let _ := ZMod.algebra L p
  have : Fintype L := Fintype.ofFinite L
  have hcard : Nat.card L = p ^ Module.finrank (ZMod p) L := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have hfr : FiniteField.frobeniusAlgHom (ZMod p) L ^ m = 1 := by
    ext z
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card, AlgHom.one_apply,
      ]
    exact h z
  have hd := orderOf_dvd_of_pow_eq_one hfr
  rw [FiniteField.orderOf_frobeniusAlgHom] at hd
  obtain ⟨k, hk⟩ := hd
  exact ⟨k, by rw [hcard, ← pow_mul, ← hk]⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
