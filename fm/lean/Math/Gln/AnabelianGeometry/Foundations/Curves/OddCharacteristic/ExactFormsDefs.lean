import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

def HasExactFormDivisorGe (G : HDiv k F) : Prop :=
  ∃ g : F, dd (k := k) g ≠ 0 ∧ FormIn (-G) (dd (k := k) g)

def NoExactFormTriple (p l n : ℕ) (A B D : HDiv k F) : Prop :=
  ∀ i : ℕ, 0 < i → i < n → ¬ l ∣ i →
    ¬ HasExactFormDivisorGe (((p * i : ℕ) : ℤ) • D + ((p * i / n : ℕ) : ℤ) • A - ((p * i / n + 1 : ℕ) : ℤ) • B)

def WTh (p : ℕ) (D : HDiv k F) : Prop := HasExactFormDivisorGe ((p : ℤ) • D)

def IsReducedPair (A B : HDiv k F) : Prop := 0 ≤ A ∧ 0 ≤ B ∧ (∀ V, (A + B) V ≤ 1) ∧ A ≠ 0

def HasNoGoodReducedPair (p l n : ℕ) (D : HDiv k F) : Prop :=
  ∀ A B : HDiv k F, IsReducedPair A B → A - B + (n : ℤ) • D ∈ Prin k F → ¬ NoExactFormTriple p l n A B D

variable (k F) in
def WGa (n : ℕ) : AddSubgroup (HDiv k F × HDiv k F) where
  carrier := {x | x.2 ∈ DegreeZeroDivisors k F ∧ x.1 + (n : ℤ) • x.2 ∈ Prin k F}
  zero_mem' := ⟨(DegreeZeroDivisors k F).zero_mem, by simpa using (Prin k F).zero_mem⟩
  add_mem' := by
    rintro ⟨E₁, D₁⟩ ⟨E₂, D₂⟩ ⟨h₁, p₁⟩ ⟨h₂, p₂⟩
    refine ⟨(DegreeZeroDivisors k F).add_mem h₁ h₂, ?_⟩
    have := (Prin k F).add_mem p₁ p₂
    simp only [Prod.fst_add, Prod.snd_add, smul_add]
    convert this using 1
    abel
  neg_mem' := by
    rintro ⟨E, D⟩ ⟨h, hp⟩
    refine ⟨(DegreeZeroDivisors k F).neg_mem h, ?_⟩
    have := (Prin k F).neg_mem hp
    simp only [Prod.fst_neg, Prod.snd_neg, smul_neg]
    convert this using 1
    abel

theorem mem_divisorRootPairs_iff (n : ℕ) (E D : HDiv k F) :
    (E, D) ∈ WGa k F n ↔ D.deg = 0 ∧ E + (n : ℤ) • D ∈ Prin k F := Iff.rfl

end G
end PadicSections

end
