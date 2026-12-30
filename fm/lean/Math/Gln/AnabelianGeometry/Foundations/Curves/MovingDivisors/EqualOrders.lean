import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.BadPlaces
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.SimplePoleReduction
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.OrderBound
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section G
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem partial_sum_eq_add_add_nonneg (E : HDiv K L) (P : HPlace K L → Prop) {Q Q' : HPlace K L} (hQ : P Q) (hQ' : P Q')
    (hne : Q ≠ Q') (hnn : ∀ R, P R → R ≠ Q → R ≠ Q' → 0 ≤ E R) :
    ∃ r : ℤ, 0 ≤ r ∧ (E.sum fun R n => if P R then n else 0) = E Q + E Q' + r ∧
      (r = 0 → ∀ R, P R → R ≠ Q → R ≠ Q' → E R = 0) := by
  set s := insert Q (insert Q' E.support) with hs
  have hsub : E.support ⊆ s := fun R hR => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hR)
  rw [Finsupp.sum_of_support_subset E hsub _ (fun _ _ => by simp)]
  have hQs : Q ∈ s := Finset.mem_insert_self _ _
  have hQ's : Q' ∈ s.erase Q := Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  rw [← Finset.add_sum_erase s _ hQs, ← Finset.add_sum_erase (s.erase Q) _ hQ's, if_pos hQ, if_pos hQ', ← add_assoc]
  have hrest : ∀ R ∈ (s.erase Q).erase Q', 0 ≤ (if P R then E R else 0) := by
    intro R hR
    have h1 := Finset.mem_erase.1 hR
    have h2 := Finset.mem_erase.1 h1.2
    split_ifs with h
    · exact hnn R h h2.1 h1.1
    · exact le_rfl
  refine ⟨_, Finset.sum_nonneg hrest, rfl, fun h0 R hR h1 h2 => ?_⟩
  by_contra hE
  have hRs : R ∈ (s.erase Q).erase Q' := Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1,
    hsub (Finsupp.mem_support_iff.2 hE)⟩⟩
  have := (Finset.sum_eq_zero_iff_of_nonneg hrest).1 h0 R hRs
  rw [if_pos hR] at this
  exact hE this

theorem coeff_eq_zero_of_partial_sum_eq_zero (E : HDiv K L) (P : HPlace K L → Prop) (hnn : ∀ R, P R → 0 ≤ E R)
    (hsum : (E.sum fun R n => if P R then n else 0) = 0) : ∀ R, P R → E R = 0 := by
  intro R hR
  by_contra hE
  have hnn' : ∀ R' ∈ E.support, 0 ≤ (if P R' then E R' else 0) := by
    intro R' _; split_ifs with h
    · exact hnn R' h
    · exact le_rfl
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn').1 hsum R (Finsupp.mem_support_iff.2 hE)
  rw [if_pos hR] at this
  exact hE this

theorem order_eq_of_valuation_eq {f g : L} {E E' : HDiv K L} (hf : IsDivOf K L f E) (hg : IsDivOf K L g E')
    {R : HPlace K L} {t : L} (ht : IsUnif R t) (h : R.1.valuation f = R.1.valuation g) : E R = E' R := by
  rw [hf R t ht, hg R t ht] at h
  have a1 := (valuation_zpow_le_zpow_iff_of_isUnif₂ ht _ _).1 h.le
  have a2 := (valuation_zpow_le_zpow_iff_of_isUnif₂ ht _ _).1 h.ge
  omega

end G
end PadicSections.G.LocalCurveModels
