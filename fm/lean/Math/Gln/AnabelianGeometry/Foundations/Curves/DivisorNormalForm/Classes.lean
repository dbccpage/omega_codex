import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNormalForm.TranslatesMissClass
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNormalForm.RoundingArithmetic
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero

namespace PadicSections
namespace G

open B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

noncomputable def SumOfPlacesDivisor (S : Finset (HPlace k F)) : HDiv k F :=
  ∑ V ∈ S, Finsupp.single V (1 : ℤ)

theorem sumOfPlacesDivisor_apply (S : Finset (HPlace k F)) (V : HPlace k F) :
    SumOfPlacesDivisor S V ≠ 0 ↔ V ∈ S := by
  classical
  unfold SumOfPlacesDivisor
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h <;> simp [h]

theorem deg_sum_smul_eq_zero (s : Finset ℕ) (a : ℕ → ℤ) (E : ℕ → HDiv k F)
    (h : ∀ c, (E c).deg = 0) : HDiv.deg (∑ c ∈ s, a c • E c) = 0 := by
  change (degHom k F) (∑ c ∈ s, a c • E c) = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [map_zsmul]
  change a c • (E c).deg = 0
  rw [h c, smul_zero]

theorem sum_smul_update_of_eq_zero (s : Finset ℕ) (a : ℕ → ℤ) (E : ℕ → HDiv k F) (n : ℕ) (R : HDiv k F)
    (hn : n ∈ s) (hE : E n = 0) :
    ∑ c ∈ s, a c • Function.update E n R c = ∑ c ∈ s, a c • E c + a n • R := by
  classical
  have hpt : ∀ c, a c • Function.update E n R c =
      a c • E c + (if c = n then a c • R else 0) := by
    intro c
    by_cases hc : c = n
    · subst hc; simp [hE]
    · simp [hc]
  rw [Finset.sum_congr rfl (fun c _ => hpt c), Finset.sum_add_distrib, Finset.sum_ite_eq' s n]
  rw [if_pos hn]

noncomputable def RoundedDivisorSum (l : ℕ) (E : ℕ → HDiv k F) (m : HDiv k F) (j : ℕ) : HDiv k F :=
  (j : ℤ) • m + ∑ c ∈ Finset.range l, Lrh l ((j : ℤ) * c) • E c

open Classical in
noncomputable def SupportPlacesUnion (l : ℕ) (E : ℕ → HDiv k F) (Z : HDiv k F) : Finset (HPlace k F) :=
  Z.support ∪ (Finset.range l).biUnion (fun c => (E c).support)

def ReducedClassesInvariant (l : ℕ) (BB m Z : HDiv k F) (n : ℕ) : Prop :=
  ∃ E : ℕ → HDiv k F, (∀ c, IsReducedDivisor₂ (E c)) ∧ (∀ c, (E c).deg = 0) ∧
    (∀ c c' V, c ≠ c' → E c V ≠ 0 → E c' V = 0) ∧ (∀ c, (c ≤ n ∨ l / 2 < c) → E c = 0) ∧
    (∀ c V, Z V ≠ 0 → E c V = 0) ∧
    ∀ j : ℕ, 2 ≤ j → 2 * j < l → n < CeilDivTwoMul l j → ¬ HasNonzeroRiemannRochSpace BB (RoundedDivisorSum l E m j)

theorem reducedClassesInvariant_div_two (l : ℕ) (BB m Z : HDiv k F) : ReducedClassesInvariant l BB m Z (l / 2) := by
  refine ⟨fun _ => 0, fun _ _ => by simp, fun _ => by simp [HDiv.deg],
    fun _ _ _ _ h => absurd h (by simp), fun _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  intro j hj hjl hc
  have := two_mul_ceilDivTwoMul_lt hj hjl
  omega

end

end G
end PadicSections
