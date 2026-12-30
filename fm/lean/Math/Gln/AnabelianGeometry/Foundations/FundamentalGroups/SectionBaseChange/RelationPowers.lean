import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionBaseChange.FrobeniusPowers

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace FrobeniusRelationPowers

open B PuncturedLineFrobeniusOrbits FrobeniusPowers

variable {k : Type} [Field k] {l n : ℕ} {b : Fin n → Option k}

theorem keeps_symm [IsAlgClosed k] (ph : MarkedLineTower l b ≃+* MarkedLineTower l b) (Q : ℕ) (hQ : 0 < Q) (h1 : FixesLineCoordinate l b ph)
    (h2 : ActsAsPowOnConstants l b Q ph) (x : RatFunc k) :
    ∃ y : RatFunc k, ph.symm (algebraMap (RatFunc k) (MarkedLineTower l b) x) = algebraMap (RatFunc k) (MarkedLineTower l b) y := by
  apply CoverDatumTransport.keepsL ph.symm
  · rw [RingEquiv.symm_apply_eq]; exact h1.symm
  · intro c
    obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq c hQ
    exact ⟨c', by rw [RingEquiv.symm_apply_eq, h2 c', hc']⟩

theorem pow_rel {K : Type} [Field K] {k2 : Type} [Field k2] {b2 : Fin n → Option k2}
    (al : MarkedLineGaloisGroup l b ≃ₜ* MarkedLineGaloisGroup l b2) (s : HE.GK K → (MarkedLineTower l b2 ≃+* MarkedLineTower l b2))
    (hm : ∀ g₁ g₂ x, s (g₁ * g₂) x = s g₁ (s g₂ x)) (ph : MarkedLineTower l b ≃+* MarkedLineTower l b)
    (hk : ∀ x : RatFunc k, ∃ y : RatFunc k,
      ph.symm (algebraMap (RatFunc k) (MarkedLineTower l b) x) = algebraMap (RatFunc k) (MarkedLineTower l b) y)
    (g : HE.GK K) (h : ∀ σ σ' : MarkedLineGaloisGroup l b, twIsConj ph σ σ' → ∀ x, (al σ') (s g x) = s g ((al σ) x)) :
    ∀ (m : ℕ) (σ σ' : MarkedLineGaloisGroup l b), twIsConj ((ph : RingAut (MarkedLineTower l b)) ^ m) σ σ' →
      ∀ x, (al σ') (s (g ^ m) x) = s (g ^ m) ((al σ) x) := by
  intro m
  induction m with
  | zero =>
    intro σ σ' hc x
    have : σ' = σ := AlgEquiv.ext fun y => hc y
    subst this
    simp only [pow_zero]
    have h1 : ∀ y, s 1 y = y := by
      intro y
      have := hm 1 1 ((s 1).symm y)
      simp only [mul_one, RingEquiv.apply_symm_apply] at this
      exact this.symm
    rw [h1, h1]
  | succ m ih =>
    intro σ σ' hc x
    obtain ⟨τ, hτ⟩ := CoverDatumTransport.conjEx ph hk σ
    have hinv : ∀ y, ((ph : RingAut (MarkedLineTower l b)) ^ (m + 1)).symm y =
        ph.symm (((ph : RingAut (MarkedLineTower l b)) ^ m).symm y) := by
      intro y
      apply ((ph : RingAut (MarkedLineTower l b)) ^ (m + 1)).injective
      rw [RingEquiv.apply_symm_apply, pow_apply, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    have hc2 : twIsConj ((ph : RingAut (MarkedLineTower l b)) ^ m) τ σ' := by
      intro y
      rw [hc y, hτ, hinv, pow_apply]
    rw [pow_succ, hm, hm, ih τ σ' hc2, h σ τ hτ]

end FrobeniusRelationPowers
end HR
end G
end PadicSections
