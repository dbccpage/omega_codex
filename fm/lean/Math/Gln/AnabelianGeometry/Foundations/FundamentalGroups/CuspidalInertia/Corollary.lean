import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.FrobeniusPower
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.OneSidedCuspStatements

noncomputable section

namespace PadicSections
namespace G

open B

def FrobeniusPowStabilizesLayer : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l →
    ∀ (Q : ℕ) (ph : twT k L A l S ≃+* twT k L A l S), twFrob Q ph →
    ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
      ∃ m : ℕ, 1 ≤ m ∧ ∀ y : twT k L A l S, y ∈ IntermediateField.fixedField H ↔
        (ph ^ m) y ∈ IntermediateField.fixedField H

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem twIsConj_pow_pow (ph : twT k L A l S ≃+* twT k L A l S) (g g' : towerGaloisGroup₂ k L A l S)
    (h : twIsConj ph g g') (j : ℕ) : twIsConj ph (g ^ j) (g' ^ j) := by
  induction j with
  | zero => intro a; simp
  | succ j ih =>
    intro a
    rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, h a, ih]
    simp

theorem twIsConj_pow_self_pow_pow (ph : twT k L A l S ≃+* twT k L A l S) (Q : ℕ) (x : towerGaloisGroup₂ k L A l S)
    (h : twIsConj ph x (x ^ Q)) (n : ℕ) : twIsConj (ph ^ n) x (x ^ (Q ^ n)) := by
  induction n with
  | zero =>
    intro a
    rw [pow_zero, pow_one, ringEquiv_pow_zero_apply₂]
    congr 1
  | succ n ih =>
    intro a
    have h2 := twIsConj_pow_pow ph x (x ^ Q) h (Q ^ n)
    rw [succ_apply, succ_symm_apply, ← ih, ← h2, ← pow_mul, ← pow_succ']

theorem cusp_corollary_of_halves (hSt : FrobeniusPowStabilizesLayer) (hOne : FrobeniusEigenKilledByUnramified) (hTwo : CuspidalOfKilledByUnramified) :
    FrobeniusEigenMemInertia := by
  intro k L A _ _ _ _ _ l S hb hC Q ph hF x hx hconj
  refine hTwo k L A l S hb hC x hx fun H hxH hHo ch hcho hur => ?_
  obtain ⟨m, hm, hst⟩ := hSt k L A l S hb Q ph hF H hHo
  exact hOne k L A l S hb hC (Q ^ m) (ph ^ m) (twFrob_pow ph Q hF m hm) H hHo hst ⟨x, hxH⟩
    (twIsConj_pow_self_pow_pow ph Q x hconj m) ch hcho hur

end G
end PadicSections

end
