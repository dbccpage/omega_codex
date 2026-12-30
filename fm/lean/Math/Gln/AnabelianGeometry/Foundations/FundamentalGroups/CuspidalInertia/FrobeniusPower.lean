import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.CuspConjugation

noncomputable section

namespace PadicSections
namespace G

open B

theorem succ_apply {R : Type} [Ring R] (ph : R ≃+* R) (n : ℕ) (x : R) :
    (ph ^ (n + 1)) x = ph ((ph ^ n) x) := by
  rw [pow_succ']; rfl

theorem succ_symm_apply {R : Type} [Ring R] (ph : R ≃+* R) (n : ℕ) (x : R) :
    (ph ^ (n + 1)).symm x = (ph ^ n).symm (ph.symm x) := by
  rw [pow_succ']; rfl

theorem ringEquiv_pow_zero_apply₂ {R : Type} [Ring R] (ph : R ≃+* R) (x : R) :
    (ph ^ 0) x = x := by
  rw [pow_zero]; rfl

theorem ringEquiv_pow_apply_eq_iterate₄ {R : Type} [Ring R] (ph : R ≃+* R) (n : ℕ) (x : R) :
    (ph ^ n) x = (⇑ph)^[n] x := by
  induction n generalizing x with
  | zero => exact ringEquiv_pow_zero_apply₂ ph x
  | succ n ih => rw [Function.iterate_succ_apply', ← ih, succ_apply]


section Tw

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem pow_maps_base_into_base (ph : twT k L A l S ≃+* twT k L A l S)
    (h : ∀ x : L, ∃ y : L, ph (algebraMap L _ x) = algebraMap L _ y) (n : ℕ) :
    ∀ x : L, ∃ y : L, (ph ^ n) (algebraMap L _ x) = algebraMap L _ y := by
  induction n with
  | zero => exact fun x => ⟨x, ringEquiv_pow_zero_apply₂ ph _⟩
  | succ n ih =>
    intro x
    obtain ⟨y, hy⟩ := ih x
    obtain ⟨y', hy'⟩ := h y
    exact ⟨y', by rw [succ_apply, hy, hy']⟩

theorem pow_symm_maps_base_into_base (ph : twT k L A l S ≃+* twT k L A l S)
    (h : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y) (n : ℕ) :
    ∀ x : L, ∃ y : L, (ph ^ n).symm (algebraMap L _ x) = algebraMap L _ y := by
  induction n with
  | zero => exact fun x => ⟨x, by rw [pow_zero]; rfl⟩
  | succ n ih =>
    intro x
    obtain ⟨y, hy⟩ := h x
    obtain ⟨y', hy'⟩ := ih y
    exact ⟨y', by rw [succ_symm_apply, hy, hy']⟩

theorem frobenius_pow_apply_constant₂ (ph : twT k L A l S ≃+* twT k L A l S) (Q : ℕ)
    (h : ∀ c : k, ph (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c) ^ Q)
    (n : ℕ) (c : k) :
    (ph ^ n) (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c) ^ (Q ^ n) := by
  induction n with
  | zero => rw [ringEquiv_pow_zero_apply₂, pow_zero, pow_one]
  | succ n ih => rw [succ_apply, ih, map_pow, h, ← pow_mul, pow_succ']

theorem twOverSet_iff_comap_pow (ph : twT k L A l S ≃+* twT k L A l S)
    (h : ∀ W : ValuationSubring (twT k L A l S),
      (twOverSet k L S _ W ↔ twOverSet k L S _ (W.comap ph.toRingHom))) (n : ℕ) :
    ∀ W : ValuationSubring (twT k L A l S),
      (twOverSet k L S _ W ↔ twOverSet k L S _ (W.comap (ph ^ n).toRingHom)) := by
  induction n with
  | zero =>
    intro W
    have e : W.comap (ph ^ 0).toRingHom = W := by
      ext a; rw [ValuationSubring.mem_comap]; exact Iff.of_eq (congrArg (· ∈ W) (ringEquiv_pow_zero_apply₂ ph a))
    rw [e]
  | succ n ih =>
    intro W
    have e : W.comap (ph ^ (n + 1)).toRingHom = (W.comap ph.toRingHom).comap (ph ^ n).toRingHom := by
      ext a
      rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, ValuationSubring.mem_comap]
      exact Iff.of_eq (congrArg (· ∈ W) (succ_apply ph n a))
    rw [e]
    exact (h W).trans (ih _)

theorem twFrob_pow (ph : twT k L A l S ≃+* twT k L A l S) (Q : ℕ) (hF : twFrob Q ph)
    (n : ℕ) (hn : 1 ≤ n) : twFrob (Q ^ n) (ph ^ n) := by
  obtain ⟨⟨d, hd, hQ⟩, h2, h3, h4, h5, h6⟩ := hF
  refine ⟨⟨d * n, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), by
    rw [hQ, pow_mul]⟩, pow_maps_base_into_base ph h2 n, pow_symm_maps_base_into_base ph h3 n,
    frobenius_pow_apply_constant₂ ph Q h4 n, fun x => ?_, twOverSet_iff_comap_pow ph h6 n⟩
  apply (h5 x).subset
  rintro y ⟨m, rfl⟩
  refine ⟨n * m, ?_⟩
  have hf : (⇑(ph ^ n)) = (⇑ph)^[n] := funext (ringEquiv_pow_apply_eq_iterate₄ ph n)
  rw [hf, ← Function.iterate_mul]

end Tw

end G
end PadicSections

end
