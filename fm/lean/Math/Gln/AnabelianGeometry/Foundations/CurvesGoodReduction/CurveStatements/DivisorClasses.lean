import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs

universe u

namespace PadicSections
namespace V

open B

def IsAlgebraicConstantExtension (K k F₀ F : Type u) [Field K] [Field k] [Field F₀] [Field F] [Algebra K k]
    [Algebra k F] [Algebra F₀ F] [Algebra K F₀] : Prop :=
  Algebra.IsAlgebraic K k ∧ IntermediateField.adjoin k (Set.range (algebraMap F₀ F)) = ⊤ ∧
    ∀ s : Finset F₀, LinearIndependent K (fun x : s => (x : F₀)) →
      LinearIndependent k (fun x : s => algebraMap F₀ F x)

def GaloisFixesBaseFunctionField₂ {k F₀ F : Type u} [Field k] [Field F₀] [Field F] [Algebra k F] [Algebra F₀ F]
    (s : ConstantPreservingAut₃ k F) : Prop :=
  ∀ a : F₀, s.σ (algebraMap F₀ F a) = algebraMap F₀ F a

def DivisorClassGaloisDescent : Prop := ∀ (K k F₀ F : Type u) [Field K] [PerfectField K] [Field k] [IsAlgClosed k]
  [Field F₀] [Field F] [Algebra K k] [Algebra k F] [Algebra F₀ F] [Algebra K F₀],
  IsAlgebraicConstantExtension K k F₀ F → IsFunField K F₀ → IsFunField k F →
  ∀ V₀ : HPlace K F₀, V₀.deg = 1 → ∀ c : Pic k F,
    (∀ s : ConstantPreservingAut₃ k F, GaloisFixesBaseFunctionField₂ (F₀ := F₀) s → Pic.push s c = c) →
    ∃ D : HDiv k F, (QuotientAddGroup.mk D : Pic k F) = c ∧
      ∀ s : ConstantPreservingAut₃ k F, GaloisFixesBaseFunctionField₂ (F₀ := F₀) s → HDiv.push s D = D

def Pic0Divisible : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ N : ℕ, 1 ≤ N → ∀ x : PicardZero k F, ∃ y : PicardZero k F, N • y = x

def Pic0DivisiblePrimeToChar : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 → ∀ x : PicardZero k F, ∃ y : PicardZero k F, N • y = x

def Pic0TorsionCard : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ g : ℕ, IsGenus k F g → ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 →
    Finite (Pic0Tors k F N) ∧ Nat.card (Pic0Tors k F N) = N ^ (2 * g)

def Pic0TorsionStructure : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ g : ℕ, IsGenus k F g → ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 →
    Nonempty (Pic0Tors k F N ≃+ (Fin (2 * g) → ZMod N))

def NTorsionAddSubgroup (A : Type u) [AddCommGroup A] (n : ℕ) : AddSubgroup A where
  carrier := {x | n • x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at *
    rw [smul_add, hx, hy, add_zero]
  neg_mem' := by
    intro x hx
    simp only [Set.mem_setOf_eq] at *
    rw [smul_neg, hx, neg_zero]

def TorsionStructureOfCard : Prop := ∀ (A : Type u) [AddCommGroup A] (N r : ℕ), 1 ≤ N →
  (∀ M : ℕ, M ∣ N → Finite (NTorsionAddSubgroup A M) ∧ Nat.card (NTorsionAddSubgroup A M) = M ^ r) →
    Nonempty (NTorsionAddSubgroup A N ≃+ (Fin r → ZMod N))

end V
end PadicSections
