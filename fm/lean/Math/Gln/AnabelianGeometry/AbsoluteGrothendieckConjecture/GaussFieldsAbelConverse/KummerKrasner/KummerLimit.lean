import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.KummerKrasner.Resolvent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Existence.KummerData

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

def iteratedRoot {CC : Type} [NontriviallyNormedField CC] (rt : CC → CC) (a : CC) : ℕ → CC
  | 0 => a
  | n + 1 => rt (iteratedRoot rt a n)

def compatibleRootSystem₂ {CC : Type} [NontriviallyNormedField CC] (p : ℕ) (rt : CC → CC) (al : CC) (k j : ℕ) : CC :=
  if j ≤ k then al ^ (p ^ (k - j)) else iteratedRoot rt al (j - k)

theorem rootFamily_of_le {CC : Type} [NontriviallyNormedField CC] (p : ℕ) (rt : CC → CC) (al : CC) (k j : ℕ) (h : k ≤ j) :
    compatibleRootSystem₂ p rt al k j = iteratedRoot rt al (j - k) := by
  unfold compatibleRootSystem₂
  split_ifs with h1
  · have : j = k := le_antisymm h1 h
    subst this; simp [iteratedRoot]
  · rfl

theorem isCompatiblePowRoots_rootFamily {CC : Type} [NontriviallyNormedField CC] (p : ℕ) (rt : CC → CC) (hrt : ∀ a, rt a ^ p = a)
    (al : CC) (k : ℕ) : isCompatiblePowRoots p (al ^ (p ^ k)) (compatibleRootSystem₂ p rt al k) := by
  refine ⟨by simp [compatibleRootSystem₂], fun n => ?_⟩
  by_cases hn : n + 1 ≤ k
  · have h2 : n ≤ k := by omega
    simp only [compatibleRootSystem₂, if_pos hn, if_pos h2]
    rw [← pow_mul, ← pow_succ, show k - n = k - (n + 1) + 1 by omega]
  · rw [rootFamily_of_le p rt al k (n + 1) (by omega), rootFamily_of_le p rt al k n (by omega),
      show n + 1 - k = (n - k) + 1 by omega]
    exact hrt _

theorem limitOfKummerMaps_of_extensionStatement (hE : ExtensionStatement) : KummerStatement := by
  intro p _ CC _ _ _ _ _ S ε P hε hP
  have hp := (Fact.out : p.Prime)
  choose al hal0 halF hal using fun k => exists_kummer_resolvent hE S ε hε P hP k
  choose rt hrt using fun a : CC => IsAlgClosed.exists_pow_nat_eq a hp.pos
  have apply_eq_root_pow_mul := (kummerDataExists_thm p CC S).2.2.1 ε hε
  have hne : ∀ k, al k ^ (p ^ k) ≠ 0 := fun k => pow_ne_zero _ (hal0 k)
  choose κ hκ using fun k =>
    apply_eq_root_pow_mul _ (halF k) (hne k) (compatibleRootSystem₂ p rt (al k) k) (isCompatiblePowRoots_rootFamily p rt hrt (al k) k)
  refine ⟨fun k => al k ^ (p ^ k), fun k => compatibleRootSystem₂ p rt (al k) k, κ, fun k =>
    ⟨halF k, hne k, isCompatiblePowRoots_rootFamily p rt hrt (al k) k, hκ k, fun σ => ?_⟩⟩
  have hnz : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h1 := hκ k σ k
  have h2 := hal k σ
  have hrk : compatibleRootSystem₂ p rt (al k) k k = al k := by simp [compatibleRootSystem₂]
  rw [hrk] at h1
  rw [h1] at h2
  have h3 := mul_right_cancel₀ (hal0 k) h2
  exact ZMod.val_injective _
    ((isCompatibleRootsOfUnity_isPrimitiveRoot hε k).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h3).symm

end AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner

end
