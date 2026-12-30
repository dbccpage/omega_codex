import Mathlib

namespace PadicSections
namespace G

def PrimePowTorsionSubgroup {A : Type} [AddCommGroup A] (l n : ℕ) : AddSubgroup A where
  carrier := {x | l ^ n • x = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_add, ha, hb, add_zero]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_neg, ha, neg_zero]

def PrimePowTorsionMulMap {A : Type} [AddCommGroup A] (l c : ℕ) :
    PrimePowTorsionSubgroup (A := A) l (c + 1) →+ PrimePowTorsionSubgroup (A := A) l c where
  toFun y := ⟨l • (y : A), by
    have h : l ^ (c + 1) • (y : A) = 0 := y.2
    show l ^ c • l • (y : A) = 0
    rw [smul_smul, ← pow_succ]
    exact h⟩
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [smul_add]

theorem torsion_divisible_of_card_torsion (A : Type) [AddCommGroup A] (l r : ℕ) (hl : l.Prime)
    (h : ∀ c : ℕ, Finite {x : A // l ^ c • x = 0} ∧ Nat.card {x : A // l ^ c • x = 0} = l ^ (r * c))
    (c : ℕ) (x : A) (hx : l ^ c • x = 0) : ∃ y : A, l • y = x ∧ l ^ (c + 1) • y = 0 := by
  have hT : ∀ n, Nat.card (PrimePowTorsionSubgroup (A := A) l n) = l ^ (r * n) := fun n => (h n).2
  have : Finite (PrimePowTorsionSubgroup (A := A) l c) := (h c).1
  have : Finite (PrimePowTorsionSubgroup (A := A) l (c + 1)) := (h (c + 1)).1
  set f := PrimePowTorsionMulMap (A := A) l c with hf
  have e : f.ker ≃ PrimePowTorsionSubgroup (A := A) l 1 :=
    { toFun := fun y => ⟨(y.1 : A), by
        have h0 := y.2
        rw [AddMonoidHom.mem_ker] at h0
        have h1 := congrArg Subtype.val h0
        show l ^ 1 • (y.1 : A) = 0
        rw [pow_one]
        simpa [hf, PrimePowTorsionMulMap] using h1⟩
      invFun := fun x => ⟨⟨(x : A), by
          have hx1 : l ^ 1 • (x : A) = 0 := x.2
          rw [pow_one] at hx1
          show l ^ (c + 1) • (x : A) = 0
          rw [pow_succ, mul_smul, hx1, smul_zero]⟩, by
        have hx1 : l ^ 1 • (x : A) = 0 := x.2
        rw [pow_one] at hx1
        rw [AddMonoidHom.mem_ker]
        apply Subtype.ext
        simpa [hf, PrimePowTorsionMulMap] using hx1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hker : Nat.card f.ker = l ^ r := by
    have h1 := hT 1
    rw [mul_one] at h1
    rw [← h1]
    exact Nat.card_congr e
  have h1 := AddSubgroup.card_mul_index f.ker
  rw [AddSubgroup.index_ker, hker, hT] at h1
  have h2 : Nat.card f.range = Nat.card (PrimePowTorsionSubgroup (A := A) l c) := by
    rw [hT]
    have h3 : l ^ (r * (c + 1)) = l ^ r * l ^ (r * c) := by ring
    rw [h3] at h1
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hl.pos r) h1
  have htop : f.range = ⊤ := (AddSubgroup.card_eq_iff_eq_top _).1 h2
  obtain ⟨y, hy⟩ := (AddMonoidHom.range_eq_top.1 htop) ⟨x, hx⟩
  refine ⟨(y : A), ?_, y.2⟩
  have h4 := congrArg Subtype.val hy
  simpa [hf, PrimePowTorsionMulMap] using h4

end G
end PadicSections
