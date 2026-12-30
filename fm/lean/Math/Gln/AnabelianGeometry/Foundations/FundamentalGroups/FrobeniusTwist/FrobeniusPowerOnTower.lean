import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusTwist.FrobeniusPower

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  {l : ℕ} {S : Set (HPlace k L)}

theorem frobenius_pow_trans_galois (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S) (hph : twFrob Q ph)
    (ga : towerGaloisGroup₂ k L A l S) (s : ℕ) (hs : 1 ≤ s) :
    twFrob (Q ^ s) ((ph ^ s).trans ga.toRingEquiv) := by
  obtain ⟨⟨d, hd, hQ⟩, h2, h3, h4, h5, h6⟩ := hph
  have hL : ∀ x : L, ((ph ^ s).trans ga.toRingEquiv) (algebraMap L _ x) =
      (ph ^ s) (algebraMap L _ x) := by
    intro x
    obtain ⟨y, hy⟩ := pow_algebraMap_mem_base ph h2 s x
    change ga ((ph ^ s) (algebraMap L _ x)) = _
    rw [hy, AlgEquiv.commutes]
  refine ⟨⟨d * s, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
    by rw [hQ, pow_mul]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hL]
    exact pow_algebraMap_mem_base ph h2 s x
  · intro x
    obtain ⟨y, hy⟩ := towerRingEquiv_pow_symm_preserves_base ph h3 s x
    refine ⟨y, ?_⟩
    rw [RingEquiv.symm_trans_apply]
    have : ga.toRingEquiv.symm (algebraMap L _ x) = algebraMap L _ x := by
      change ga.symm (algebraMap L _ x) = _
      exact AlgEquiv.commutes _ _
    rw [this, hy]
  · intro c
    rw [hL, frobenius_pow_apply_const₂ ph Q h4 s c]
  · intro x
    have key : ∀ m : ℕ, (∃ y : L, (⇑((ph ^ s).trans ga.toRingEquiv))^[m] (algebraMap L _ x) =
        algebraMap L _ y) ∧ (⇑((ph ^ s).trans ga.toRingEquiv))^[m] (algebraMap L _ x) =
        (⇑ph)^[s * m] (algebraMap L _ x) := by
      intro m
      induction m with
      | zero => exact ⟨⟨x, rfl⟩, rfl⟩
      | succ m ih =>
        obtain ⟨⟨y, hy⟩, he⟩ := ih
        rw [Function.iterate_succ_apply', hy, hL]
        obtain ⟨z, hz⟩ := pow_algebraMap_mem_base ph h2 s y
        refine ⟨⟨z, hz⟩, ?_⟩
        rw [← hy, he, towerRingEquiv_pow_apply_eq_iterate, show s * (m + 1) = s + s * m by ring,
          Function.iterate_add_apply]
    apply (h5 x).subset
    rintro z ⟨m, rfl⟩
    exact ⟨s * m, ((key m).2).symm⟩
  · intro W
    have hc : W.comap ((ph ^ s).trans ga.toRingEquiv).toRingHom =
        (W.comap ga.toRingEquiv.toRingHom).comap (ph ^ s).toRingHom := by
      ext x
      rfl
    rw [hc, ← liesOverSet_comap_pow_iff ph h6 s, liesOverSet_comap_galois_iff]

end G
end PadicSections

end
