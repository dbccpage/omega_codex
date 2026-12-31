import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  {l : ℕ} {S : Set (HPlace k L)}

theorem towerRingEquiv_mul_symm_apply (f g : twT k L A l S ≃+* twT k L A l S) (x : twT k L A l S) :
    (f * g).symm x = g.symm (f.symm x) := by
  apply (f * g).injective
  rw [RingEquiv.apply_symm_apply, RingAut.mul_apply, RingEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply]

theorem pow_algebraMap_mem_base (ph : twT k L A l S ≃+* twT k L A l S)
    (h2 : ∀ x : L, ∃ y : L, ph (algebraMap L _ x) = algebraMap L _ y) :
    ∀ (n : ℕ) (x : L), ∃ y : L, (ph ^ n) (algebraMap L _ x) = algebraMap L _ y := by
  intro n
  induction n with
  | zero => intro x; exact ⟨x, rfl⟩
  | succ n ih =>
    intro x
    obtain ⟨y, hy⟩ := ih x
    obtain ⟨z, hz⟩ := h2 y
    exact ⟨z, by rw [pow_succ', RingAut.mul_apply, hy, hz]⟩

theorem towerRingEquiv_pow_symm_preserves_base (ph : twT k L A l S ≃+* twT k L A l S)
    (h3 : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y) :
    ∀ (n : ℕ) (x : L), ∃ y : L, (ph ^ n).symm (algebraMap L _ x) = algebraMap L _ y := by
  intro n
  induction n with
  | zero => intro x; exact ⟨x, rfl⟩
  | succ n ih =>
    intro x
    obtain ⟨y, hy⟩ := ih x
    obtain ⟨z, hz⟩ := h3 y
    exact ⟨z, by rw [pow_succ, towerRingEquiv_mul_symm_apply, hy, hz]⟩

theorem frobenius_pow_apply_const₂ (ph : twT k L A l S ≃+* twT k L A l S) (Q : ℕ)
    (h4 : ∀ c : k, ph (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c) ^ Q) :
    ∀ (n : ℕ) (c : k), (ph ^ n) (algebraMap L _ (algebraMap k L c)) =
      algebraMap L _ (algebraMap k L c) ^ (Q ^ n) := by
  intro n
  induction n with
  | zero => intro c; simp
  | succ n ih =>
    intro c
    rw [pow_succ', RingAut.mul_apply, ih, map_pow, h4, ← pow_mul, pow_succ']

theorem towerRingEquiv_pow_apply_eq_iterate (ph : twT k L A l S ≃+* twT k L A l S) :
    ∀ (n : ℕ) (z : twT k L A l S), (ph ^ n) z = (⇑ph)^[n] z := by
  intro n
  induction n with
  | zero => intro z; rfl
  | succ n ih =>
    intro z
    rw [pow_succ', RingAut.mul_apply, ih, Function.iterate_succ_apply']

theorem liesOverSet_comap_pow_iff (ph : twT k L A l S ≃+* twT k L A l S)
    (h6 : ∀ W : ValuationSubring (twT k L A l S),
      (twOverSet k L S _ W ↔ twOverSet k L S _ (W.comap ph.toRingHom))) :
    ∀ (n : ℕ) (W : ValuationSubring (twT k L A l S)),
      (twOverSet k L S _ W ↔ twOverSet k L S _ (W.comap (ph ^ n).toRingHom)) := by
  intro n
  induction n with
  | zero =>
    intro W
    have : W.comap ((ph ^ 0).toRingHom) = W := by ext x; rfl
    rw [this]
  | succ n ih =>
    intro W
    have : W.comap ((ph ^ (n + 1)).toRingHom) =
        (W.comap (ph ^ n).toRingHom).comap ph.toRingHom := by
      ext x
      simp only [ValuationSubring.mem_comap]
      rw [pow_succ]
      rfl
    rw [this]
    exact (ih W).trans (h6 _)

theorem liesOverSet_comap_galois_iff (ga : towerGaloisGroup₂ k L A l S) (W : ValuationSubring (twT k L A l S)) :
    twOverSet k L S _ (W.comap ga.toRingEquiv.toRingHom) ↔ twOverSet k L S _ W := by
  have : (W.comap ga.toRingEquiv.toRingHom).comap (algebraMap L (twT k L A l S)) =
      W.comap (algebraMap L (twT k L A l S)) := by
    ext x
    simp only [ValuationSubring.mem_comap]
    change ga (algebraMap L _ x) ∈ W ↔ _
    rw [AlgEquiv.commutes]
  unfold twOverSet
  rw [this]

end G
end PadicSections

end
