import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.UnitCokernelStatement

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem twistedFrobeniusTowerAut_conj (ph : twT k L A l S ≃+* twT k L A l S) (ga : towerGaloisGroup₂ k L A l S) (s : ℕ)
    (σ : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S) (hσ : ∀ g, twIsConj (ph ^ s) g (ga⁻¹ * σ g * ga))
    (g : towerGaloisGroup₂ k L A l S) (y : twT k L A l S) :
    σ g (twistedFrobeniusTowerAut ph ga s y) = twistedFrobeniusTowerAut ph ga s (g y) := by
  have h := hσ g ((ph ^ s) y)
  rw [RingEquiv.symm_apply_apply] at h
  have h2 : (ga⁻¹ * σ g * ga) ((ph ^ s) y) = ga⁻¹ (σ g (ga ((ph ^ s) y))) := rfl
  rw [h2] at h
  have h3 := congrArg ga h
  rw [show ga (ga⁻¹ (σ g (ga ((ph ^ s) y)))) = σ g (ga ((ph ^ s) y)) from
    AlgEquiv.apply_symm_apply ga _] at h3
  exact h3

theorem frobenius_pow_apply_const (ph : twT k L A l S ≃+* twT k L A l S) (Q : ℕ)
    (hQ : ∀ c : k, ph (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c) ^ Q)
    (s : ℕ) (c : k) :
    (ph ^ s) (algebraMap L (twT k L A l S) (algebraMap k L c)) =
      algebraMap L _ (algebraMap k L c) ^ (Q ^ s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, RingAut.mul_apply, hQ, map_pow, ih, ← pow_mul, ← pow_succ]

theorem twistedFrobenius_apply_const (ph : twT k L A l S ≃+* twT k L A l S) (ga : towerGaloisGroup₂ k L A l S) (Q s : ℕ)
    (hQ : ∀ c : k, ph (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c) ^ Q)
    (c : k) :
    twistedFrobeniusTowerAut ph ga s (algebraMap L (twT k L A l S) (algebraMap k L c)) =
      algebraMap L _ (algebraMap k L c) ^ (Q ^ s) := by
  show ga ((ph ^ s) _) = _
  rw [frobenius_pow_apply_const ph Q hQ s c, map_pow, ga.commutes]

theorem twistedFrobeniusTowerAut_mem_fixedField (ph : twT k L A l S ≃+* twT k L A l S) (ga : towerGaloisGroup₂ k L A l S) (s : ℕ)
    (σ : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S) (hσ : ∀ g, twIsConj (ph ^ s) g (ga⁻¹ * σ g * ga))
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hs2 : H ≤ H.comap σ.symm.toMonoidHom)
    (x : twT k L A l S) (hx : x ∈ IntermediateField.fixedField H) :
    twistedFrobeniusTowerAut ph ga s x ∈ IntermediateField.fixedField H := by
  rw [IntermediateField.mem_fixedField_iff] at hx ⊢
  intro g hg
  have hg' : σ.symm g ∈ H := hs2 hg
  have e := twistedFrobeniusTowerAut_conj ph ga s σ hσ (σ.symm g) x
  rw [MulEquiv.apply_symm_apply] at e
  rw [e, hx _ hg']

theorem twistedFrobeniusTowerAut_symm_mem_fixedField (ph : twT k L A l S ≃+* twT k L A l S) (ga : towerGaloisGroup₂ k L A l S) (s : ℕ)
    (σ : towerGaloisGroup₂ k L A l S ≃* towerGaloisGroup₂ k L A l S) (hσ : ∀ g, twIsConj (ph ^ s) g (ga⁻¹ * σ g * ga))
    (H : Subgroup (towerGaloisGroup₂ k L A l S)) (hs1 : H ≤ H.comap σ.toMonoidHom)
    (x : twT k L A l S) (hx : x ∈ IntermediateField.fixedField H) :
    (twistedFrobeniusTowerAut ph ga s).symm x ∈ IntermediateField.fixedField H := by
  rw [IntermediateField.mem_fixedField_iff] at hx ⊢
  intro g hg
  have hg' : σ g ∈ H := hs1 hg
  have e := twistedFrobeniusTowerAut_conj ph ga s σ hσ g ((twistedFrobeniusTowerAut ph ga s).symm x)
  rw [RingEquiv.apply_symm_apply, hx _ hg'] at e
  apply (twistedFrobeniusTowerAut ph ga s).injective
  rw [RingEquiv.apply_symm_apply]; exact e.symm

end G
end PadicSections

end
