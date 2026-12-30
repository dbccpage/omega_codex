import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CoverOfLine.FrobeniusDatum

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits
namespace CoverDatumTransport

open B HR

variable {k : Type} [Field k] {l n : ℕ} {b : Fin n → Option k}

theorem keepsL (ψ : MarkedLineTower l b ≃+* MarkedLineTower l b) (ht : ψ (tM l b) = tM l b)
    (hc : ∀ c : k, ∃ c' : k, ψ (cM l b c) = cM l b c') (x : RatFunc k) :
    ∃ y : RatFunc k, ψ (algebraMap (RatFunc k) (MarkedLineTower l b) x) = algebraMap (RatFunc k) (MarkedLineTower l b) y := by
  have hp : ∀ q : Polynomial k, ∃ y : RatFunc k,
      ψ (algebraMap (RatFunc k) (MarkedLineTower l b) (algebraMap (Polynomial k) (RatFunc k) q)) =
        algebraMap (RatFunc k) (MarkedLineTower l b) y := by
    intro q
    induction q using Polynomial.induction_on with
    | C a =>
      obtain ⟨c', h⟩ := hc a
      refine ⟨algebraMap k (RatFunc k) c', ?_⟩
      rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
      exact h
    | add p q hp hq =>
      obtain ⟨y1, h1⟩ := hp
      obtain ⟨y2, h2⟩ := hq
      exact ⟨y1 + y2, by simp only [map_add, h1, h2]⟩
    | monomial m a ih =>
      obtain ⟨y, h⟩ := ih
      refine ⟨y * RatFunc.X, ?_⟩
      have hX : ψ (algebraMap (RatFunc k) (MarkedLineTower l b) RatFunc.X) = algebraMap (RatFunc k) (MarkedLineTower l b) RatFunc.X := ht
      rw [pow_succ, ← mul_assoc, map_mul, map_mul, map_mul, h, RatFunc.algebraMap_X, hX, map_mul]
  induction x using RatFunc.induction_on with
  | f p q _ =>
    obtain ⟨y1, h1⟩ := hp p
    obtain ⟨y2, h2⟩ := hp q
    exact ⟨y1 / y2, by rw [map_div₀, map_div₀, h1, h2, map_div₀]⟩

theorem conjEx (ψ : MarkedLineTower l b ≃+* MarkedLineTower l b)
    (h2 : ∀ x : RatFunc k, ∃ y : RatFunc k,
      ψ.symm (algebraMap (RatFunc k) (MarkedLineTower l b) x) = algebraMap (RatFunc k) (MarkedLineTower l b) y)
    (σ : MarkedLineGaloisGroup l b) : ∃ σ' : MarkedLineGaloisGroup l b, twIsConj ψ σ σ' := by
  let f : MarkedLineTower l b ≃+* MarkedLineTower l b := (ψ.symm.trans σ.toRingEquiv).trans ψ
  have hf : ∀ x : RatFunc k, f (algebraMap (RatFunc k) (MarkedLineTower l b) x) = algebraMap (RatFunc k) (MarkedLineTower l b) x := by
    intro x
    obtain ⟨y, hy⟩ := h2 x
    have : f (algebraMap (RatFunc k) (MarkedLineTower l b) x) = ψ (σ (ψ.symm (algebraMap (RatFunc k) (MarkedLineTower l b) x))) := rfl
    rw [this, hy, AlgEquiv.commutes, ← hy, RingEquiv.apply_symm_apply]
  exact ⟨AlgEquiv.ofRingEquiv hf, fun x => rfl⟩

end CoverDatumTransport
end PuncturedLineFrobeniusOrbits
end G
end PadicSections
