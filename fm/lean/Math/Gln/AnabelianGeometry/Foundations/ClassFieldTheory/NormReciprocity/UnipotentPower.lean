import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.Reciprocity

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem NG_sub_one_mem_span {ka K k : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Algebra ka k]
    (T : UnitRootTestData ka K k) {R : Type} [CommRing R] [Algebra k R] (γ : Fin T.m → R) (x : B.HPlace ka K) :
    T.NormOnePlusAtPlace γ x - 1 ∈ Ideal.span (Set.range γ) := by
  set I := Ideal.span (Set.range γ)
  have hp : ∀ a b : R, a - 1 ∈ I → b - 1 ∈ I → a * b - 1 ∈ I := fun a b ha hb => by
    have : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by ring
    rw [this]; exact I.add_mem (I.add_mem (I.mul_mem_right _ ha) ha) hb
  have h1 : (1 : R) - 1 ∈ I := by simp
  unfold UnitRootTestData.NormOnePlusAtPlace
  refine finprod_induction (fun r => r - 1 ∈ I) h1 hp fun σ => ?_
  refine finprod_induction (fun r => r - 1 ∈ I) h1 hp fun _ => ?_
  simp only [add_sub_cancel_left]
  exact I.sum_mem fun i _ => I.smul_of_tower_mem _ (Ideal.subset_span ⟨i, rfl⟩)

theorem pow_char_pow_eq_one_of_sub_one_mem {k : Type} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] {R : Type} [CommRing R]
    [Algebra k R] (I : Ideal R) (d j : ℕ) (hd : I ^ (d + 1) = ⊥) (hj : d + 1 ≤ p ^ j) (y : R)
    (hy : y - 1 ∈ I) : y ^ (p ^ j) = 1 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  have hz : (y - 1) ^ (p ^ j) = 0 := by
    have h1 : (y - 1) ^ (d + 1) ∈ I ^ (d + 1) := Ideal.pow_mem_pow hy _
    rw [hd, Ideal.mem_bot] at h1
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hj
    rw [hc, pow_add, h1, zero_mul]
  have := sub_pow_char_pow (R := R) (p := p) y 1 (n := j)
  rw [one_pow, hz] at this
  exact (sub_eq_zero.1 this.symm)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
