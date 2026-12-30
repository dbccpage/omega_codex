import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Transport.Towers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerAutomorphisms.ExtendToClosure
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.TowerInclusion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.TowerMonotonicity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFilling.Substatements

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusSubtowerRestriction

open B CompatibleAutomorphismTransport TowerTransport₂

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem exists_ringEquiv_restrict_functionField {l : ℕ} {S : Set (HPlace k L)} (ph : twT k L A l S ≃+* twT k L A l S)
    (h2 : ∀ x : L, ∃ y : L, ph (algebraMap L _ x) = algebraMap L _ y)
    (h3 : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y) :
    ∃ thL : L ≃+* L, ∀ x, ph (algebraMap L _ x) = algebraMap L _ (thL x) := by
  choose f hf using h2
  choose g hg using h3
  have inj := (algebraMap L (twT k L A l S)).injective
  refine ⟨{ toFun := f, invFun := g, left_inv := ?_, right_inv := ?_,
              map_mul' := ?_, map_add' := ?_ }, hf⟩
  · intro x; apply inj; rw [← hg, ← hf, RingEquiv.symm_apply_apply]
  · intro x; apply inj; rw [← hf, ← hg, RingEquiv.apply_symm_apply]
  · intro x y; apply inj; simp only [map_mul, ← hf]
  · intro x y; apply inj; simp only [map_add, ← hf]

theorem exists_ringEquiv_const_eq_pow [IsAlgClosed k] {l Q : ℕ} {S : Set (HPlace k L)}
    (ph : twT k L A l S ≃+* twT k L A l S)
    (hQ : ∃ d : ℕ, 1 ≤ d ∧ Q = ringChar k ^ d)
    (h4 : ∀ c : k, ph (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c) ^ Q) :
    ∃ thK : k ≃+* k, ∀ c, thK c = c ^ Q := by
  obtain ⟨d, hd, rfl⟩ := hQ
  have hp : ringChar k ≠ 0 := by
    intro h0
    have := h4 0
    simp [h0, zero_pow (show d ≠ 0 by omega)] at this
  have hpr : (ringChar k).Prime := (CharP.char_is_prime_or_zero k (ringChar k)).resolve_right hp
  have : Fact (ringChar k).Prime := ⟨hpr⟩
  exact ⟨iterateFrobeniusEquiv k (ringChar k) d, fun c => iterateFrobeniusEquiv_apply k (ringChar k) d c⟩

theorem over_iff {F : Type} [Field F] [Algebra L F] (thL : L ≃+* L) (Sx : Set (HPlace k L))
    (hS : ∀ V ∈ Sx, ∀ x, x ∈ V.1 ↔ thL x ∈ V.1) (W W' : ValuationSubring F)
    (h : ∀ x, x ∈ W'.comap (algebraMap L F) ↔ thL x ∈ W.comap (algebraMap L F)) :
    twOverSet k L Sx F W ↔ twOverSet k L Sx F W' := by
  constructor
  · rintro ⟨V, hV, he⟩
    refine ⟨V, hV, ?_⟩
    ext x
    exact (h x).trans (by rw [he]; exact (hS V hV x).symm)
  · rintro ⟨V, hV, he⟩
    refine ⟨V, hV, ?_⟩
    ext y
    have h1 := h (thL.symm y)
    rw [RingEquiv.apply_symm_apply, he] at h1
    have h2 := hS V hV (thL.symm y)
    rw [RingEquiv.apply_symm_apply] at h2
    exact h1.symm.trans h2

end FrobeniusSubtowerRestriction
end G
end PadicSections
