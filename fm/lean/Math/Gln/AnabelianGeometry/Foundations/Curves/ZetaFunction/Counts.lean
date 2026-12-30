import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.WeilBound.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Chebotarev.Defs
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Statement

namespace PadicSections
namespace G

open B WeilBoundSetting

def W1ClsLeaf : Prop := ∀ (p : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L] (g d : ℕ)
  (s : ConstantPreservingAut₃ k L), Frob p k L g d s →
    (∀ j : ℕ, 1 ≤ j → (PlacesFixedByIterate s j).Finite ∧ (FixedDegreeZeroClasses s j).Finite) ∧
    FunctionFieldChebotarev.PowerClassCounts (HPlace k L) (K.PlacePermOfAut s) (p ^ d) g (fun r => (FixedDegreeZeroClasses s r).ncard) ∧
    (1 ≤ g → ∀ r : ℕ, 1 ≤ r →
      ((AbsoluteGrothendieck.ClassGroupPTorsion.Eff (K.PlacePermOfAut s ^ r) (2 * g - 2)).ncard : ℤ) * (((p ^ d : ℕ) : ℤ) ^ r - 1) =
        ((FixedDegreeZeroClasses s r).ncard : ℤ) * (((p ^ d : ℕ) : ℤ) ^ (r * (g - 1)) - 1) + ((p ^ d : ℕ) : ℤ) ^ (r * g) -
          ((p ^ d : ℕ) : ℤ) ^ (r * (g - 1)))

def W1ZetaLeaf : Prop := ∀ (X : Type) (τ : Equiv.Perm X) (Q g : ℕ) (h : ℕ → ℕ), 2 ≤ Q →
  FunctionFieldChebotarev.FinFix X τ → FunctionFieldChebotarev.PowerClassCounts X τ Q g h →
  (1 ≤ g → ∀ r : ℕ, 1 ≤ r → ((AbsoluteGrothendieck.ClassGroupPTorsion.Eff (τ ^ r) (2 * g - 2)).ncard : ℤ) * ((Q : ℤ) ^ r - 1) =
    (h r : ℤ) * ((Q : ℤ) ^ (r * (g - 1)) - 1) + (Q : ℤ) ^ (r * g) - (Q : ℤ) ^ (r * (g - 1))) →
  ∃ P : Polynomial ℤ, P.Monic ∧ P.natDegree = 2 * g ∧ (complexRoots P).prod = ((Q ^ g : ℕ) : ℂ) ∧
    ∀ j : ℕ, 1 ≤ j → (({x : X | (τ ^ j) x = x}.ncard : ℕ) : ℂ) = (Q : ℂ) ^ j + 1 -
      ((complexRoots P).map (· ^ j)).sum ∧ ((h j : ℕ) : ℂ) = ((complexRoots P).map (fun α => 1 - α ^ j)).prod

theorem W1_tau_pow {k L : Type} [Field k] [Field L] [Algebra k L] (s : ConstantPreservingAut₃ k L) (j : ℕ) :
    {x : HPlace k L | (K.PlacePermOfAut s ^ j) x = x} = PlacesFixedByIterate s j := by
  ext x
  simp only [Set.mem_ofPred_eq, PlacesFixedByIterate, Equiv.Perm.coe_pow]
  rfl

theorem w1_count_of (hC : W1ClsLeaf) (hZ : W1ZetaLeaf) : W1CountLeaf := by
  intro p k L _ _ _ g d s hs
  obtain ⟨hfin, hcls, hK⟩ := hC p k L g d s hs
  have hQ2 : 2 ≤ p ^ d :=
    le_trans hs.prime.two_le (Nat.le_self_pow (by have := hs.d_pos; omega) p)
  have hff : FunctionFieldChebotarev.FinFix (HPlace k L) (K.PlacePermOfAut s) := fun m hm => by
    rw [W1_tau_pow]; exact (hfin m hm).1
  obtain ⟨P, hm, hdeg, hprod, hj⟩ := hZ (HPlace k L) (K.PlacePermOfAut s) (p ^ d) g _ hQ2 hff hcls hK
  refine ⟨P, hm, hdeg, hprod, fun j hj1 => ⟨(hfin j hj1).1, ?_, (hfin j hj1).2, (hj j hj1).2⟩⟩
  rw [← W1_tau_pow]; exact (hj j hj1).1

end G
end PadicSections
