import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardPTorsion.PrimaryPartCard
import Gln.AnabelianGeometry.Foundations.Curves.PicardPTorsion.FixedPointCount
import Gln.AnabelianGeometry.Foundations.Curves.PicardPTorsion.FiniteKernelImage

noncomputable section

namespace PadicSections
namespace G
namespace PrimaryFixedPointCount

open PadicSections.G.DivisibleGroupEndomorphism PadicSections.G.PrimaryPartCard

variable {G : Type*} [AddCommGroup G]

def primaryPartEnd (p : ℕ) (σ : AddMonoid.End G) : AddMonoid.End (prim p G) :=
  (σ.comp (prim p G).subtype).codRestrict (prim p G) (fun z => by
    obtain ⟨n, hn⟩ := z.2
    exact ⟨n, by
      show p ^ n • σ (z : G) = 0
      rw [← map_nsmul, hn, map_zero]⟩)

theorem coe_primaryPartEnd_pow (p : ℕ) (σ : AddMonoid.End G) (m : ℕ) (z : prim p G) :
    (((primaryPartEnd p σ) ^ m) z : G) = (σ ^ m) (z : G) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ']
    show ((primaryPartEnd p σ) ((primaryPartEnd p σ ^ m) z) : G) = σ ((σ ^ m) (z : G))
    rw [← ih]; rfl

def Fix (σ : AddMonoid.End G) (m : ℕ) : AddSubgroup G := (σ ^ m - 1 : AddMonoid.End G).ker

theorem mem_Fix (σ : AddMonoid.End G) (m : ℕ) (x : G) : x ∈ Fix σ m ↔ (σ ^ m) x = x := by
  show (σ ^ m) x - x = 0 ↔ _
  exact sub_eq_zero

theorem card_fixed_primaryPartEnd_pow (p : ℕ) (hp : p.Prime) (σ : AddMonoid.End G) (m : ℕ) [Finite (Fix σ m)] :
    Nat.card {z : prim p G // ((primaryPartEnd p σ) ^ m) z = z} =
      p ^ (Nat.card (Fix σ m)).factorization p := by
  rw [← card_prim (G := Fix σ m) p hp]
  apply Nat.card_congr
  exact
    { toFun := fun z => ⟨⟨z.1.1, (mem_Fix σ m _).2 (by
          rw [← coe_primaryPartEnd_pow]; exact congrArg Subtype.val z.2)⟩, by
          obtain ⟨n, hn⟩ := z.1.2
          exact ⟨n, Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact hn)⟩⟩
      invFun := fun y => ⟨⟨y.1.1, by
          obtain ⟨n, hn⟩ := y.2
          exact ⟨n, by have h := congrArg Subtype.val hn; rwa [AddSubgroup.coe_nsmul] at h⟩⟩,
        Subtype.ext (by rw [coe_primaryPartEnd_pow]; exact (mem_Fix σ m _).1 y.1.2)⟩
      left_inv := fun z => rfl
      right_inv := fun y => rfl }

theorem torsion_card_ker_nsmul_primaryPart (p : ℕ) :
    Nat.card (nsmulEndomorphism (prim p G) p).ker = Nat.card {x : G // p • x = 0} := by
  apply Nat.card_congr
  exact
    { toFun := fun z => ⟨z.1.1, by
          have h := congrArg Subtype.val (AddMonoidHom.mem_ker.1 z.2)
          rwa [nsm_apply_eq_nsmul, AddSubgroup.coe_nsmul] at h⟩
      invFun := fun y => ⟨⟨y.1, ⟨1, by rw [pow_one]; exact y.2⟩⟩,
        AddMonoidHom.mem_ker.2 (Subtype.ext (by rw [nsm_apply_eq_nsmul, AddSubgroup.coe_nsmul]; exact y.2))⟩
      left_inv := fun z => rfl
      right_inv := fun y => rfl }

theorem primePart_card_fix_mul_eq_mul_card_torsion (p : ℕ) (hp : p.Prime) (σ : AddMonoid.End G)
    (hdiv : ∀ x : G, ∃ y : G, p • y = x) (hfin : ∀ n : ℕ, 1 ≤ n → Finite {x : G // n • x = 0})
    (j : ℕ) (htriv : ∀ x : G, (p ^ 2) • x = 0 → (σ ^ j) x = x)
    [Finite (Fix σ j)] [Finite (Fix σ (j * p))] :
    p ^ (Nat.card (Fix σ (j * p))).factorization p =
      p ^ (Nat.card (Fix σ j)).factorization p * Nat.card {x : G // p • x = 0} := by
  have hprimA : ∀ x : prim p G, ∃ n : ℕ, p ^ n • x = 0 := fun x => by
    obtain ⟨n, hn⟩ := x.2
    exact ⟨n, Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact hn)⟩
  have hdivA : ∀ x : prim p G, ∃ y : prim p G, p • y = x := fun x => by
    obtain ⟨y, hy⟩ := hdiv x
    obtain ⟨n, hn⟩ := x.2
    refine ⟨⟨y, n + 1, ?_⟩, Subtype.ext ?_⟩
    · rw [pow_succ, mul_smul, hy]; exact hn
    · rw [AddSubgroup.coe_nsmul]; exact hy
  have hfinA : ∀ n : ℕ, Finite (nsmulEndomorphism (prim p G) (p ^ n)).ker := fun n => by
    haveI := hfin (p ^ n) (Nat.one_le_pow _ _ hp.pos)
    refine Finite.of_injective (β := {x : G // (p ^ n) • x = 0}) (fun z => ⟨z.1.1, by
      have h := congrArg Subtype.val (AddMonoidHom.mem_ker.1 z.2)
      rwa [nsm_apply_eq_nsmul, AddSubgroup.coe_nsmul] at h⟩) ?_
    intro a b h
    have h' := congrArg Subtype.val h
    simp only at h'
    exact Subtype.ext (Subtype.ext h')
  have htrivA : ∀ x : prim p G, (p ^ 2) • x = 0 → ((primaryPartEnd p σ) ^ j) x = x := fun x hx =>
    Subtype.ext (by
      rw [coe_primaryPartEnd_pow]; apply htriv
      have h := congrArg Subtype.val hx
      rwa [AddSubgroup.coe_nsmul] at h)
  have hKA : Finite {x : prim p G // ((primaryPartEnd p σ) ^ j) x = x} := by
    apply Nat.finite_of_card_ne_zero
    rw [card_fixed_primaryPartEnd_pow p hp σ j]
    exact pow_ne_zero _ hp.ne_zero
  have hc := DivisibleGroupFixedCount.count p hp ((primaryPartEnd p σ) ^ j) hprimA hdivA hfinA htrivA hKA
  rw [← pow_mul, card_fixed_primaryPartEnd_pow p hp σ (j * p), card_fixed_primaryPartEnd_pow p hp σ j, torsion_card_ker_nsmul_primaryPart] at hc
  exact hc

end PrimaryFixedPointCount
end G
end PadicSections
