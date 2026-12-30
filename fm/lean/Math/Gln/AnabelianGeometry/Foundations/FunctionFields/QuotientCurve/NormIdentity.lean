import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.QuotientCurve.DivisorNorm

noncomputable section

namespace PadicSections
namespace H
namespace YFixQuotB2

open PadicSections.B PadicSections.H.YFixQuotA PadicSections.H.YFixQuotA5 PadicSections.H.YFixQuotA6 PadicSections.H.YFixQuotB

variable {K FY F' : Type} [Field K] [Field FY] [Field F'] [Algebra K FY] [Algebra K F']
  [Algebra F' FY] [IsScalarTower K F' FY]
  (hint : ∀ x : FY, IsIntegral F' x)
  (hU' : ∀ P : HPlace K F', ∃ t : F', IsUnif P t)
  (hD : ∀ f : FY, f ≠ 0 → ∃ D : HDiv K FY, IsDivOf K FY f D)
  (hU : ∀ V : HPlace K FY, ∃ t : FY, IsUnif V t)
  (hD' : ∀ f : F', f ≠ 0 → ∃ D : HDiv K F', IsDivOf K F' f D)

include hU hD' in
theorem key (σ : ConstantPreservingAut₃ K FY) (h : ℕ) (hσh : σ.σ ^ h = 1)
    (hfix : ∀ f : FY, f ∈ Set.range (algebraMap F' FY) ↔ σ.σ f = f) (Q : HPlace K FY) :
    ∃ m : ℤ, DivisorNorm₂ σ h (Finsupp.single Q 1) =
      pb hint hU' hD (Finsupp.single (res hint Q) m) := by
  classical
  have hs : ∀ c : F', σ.σ (algebraMap F' FY c) = algebraMap F' FY c :=
    fun c => (hfix _).1 ⟨c, rfl⟩
  set P := res hint Q with hP
  obtain ⟨u, hu0, Du, hDu, hQ1, hS0⟩ := PadicSections.H.YFixQuotA4.approx hU hD Q
    ((pb hint hU' hD (Finsupp.single P 1)).support.erase Q) (Finset.notMem_erase Q _)
  have habove : ∀ Q', res hint Q' = P → Q' ≠ Q → Du Q' = 0 := by
    intro Q' hQ' hne
    apply hS0
    rw [Finset.mem_erase, Finsupp.mem_support_iff, divisorPullback_apply₃, hQ', Finsupp.single_eq_same,
      mul_one]
    exact ⟨hne, (ram_pos hint hU' hD hU Q').ne'⟩
  have hw := prod_div σ h hDu
  have hwfix := prod_fixed σ.σ h hσh u hu0
  obtain ⟨c, hc⟩ := (hfix _).2 hwfix
  have hw0 : ∏ i ∈ Finset.range h, (⇑σ.σ)^[i] u ≠ 0 := by
    have hne : ∀ i, (⇑σ.σ)^[i] u ≠ 0 := fun i => by
      induction i with
      | zero => exact hu0
      | succ i ih => rw [Function.iterate_succ_apply']; exact (map_ne_zero _).2 ih
    rw [Finset.prod_ne_zero_iff]
    exact fun i _ => hne i
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact hw0 hc.symm
  obtain ⟨Dc, hDc⟩ := hD' c hc0
  have hpb := isDivOf_algebraMap_pullback hint hU' hD hc0 hDc
  rw [hc] at hpb
  have heq : DivisorNorm₂ σ h Du = pb hint hU' hD Dc := PadicSections.K.HyperellipticPrincipalDivisors.div_unique hU hw hpb
  refine ⟨Dc P, ?_⟩
  ext Q''
  by_cases hQ'' : res hint Q'' = P
  · have hE : ∀ W, res hint W = P → (Du - Finsupp.single Q (1 : ℤ) : HDiv K FY) W = 0 := by
      intro W hW
      by_cases hWQ : W = Q
      · subst hWQ
        rw [Finsupp.sub_apply, Finsupp.single_eq_same, hQ1, sub_self]
      · rw [Finsupp.sub_apply, habove W hW hWQ, Finsupp.single_apply, if_neg (Ne.symm hWQ),
          sub_self]
    have h1 := divisorNorm_eq_zero_of_eq_zero_above hint σ h hs (fun P' => P' = P) _ hE Q'' hQ''
    rw [map_sub, Finsupp.sub_apply, heq, sub_eq_zero] at h1
    rw [← h1, divisorPullback_apply₃, divisorPullback_apply₃, hQ'', Finsupp.single_eq_same]
  · have hv : ∀ W, res hint W ≠ P → (Finsupp.single Q (1 : ℤ)) W = 0 := by
      intro W hW
      rw [Finsupp.single_apply, if_neg]
      rintro rfl
      exact hW rfl
    have h2 := divisorNorm_eq_zero_of_eq_zero_above hint σ h hs (fun P' => P' ≠ P) _ hv Q'' hQ''
    rw [h2, divisorPullback_apply₃, Finsupp.single_apply, if_neg (Ne.symm hQ''), mul_zero]

end YFixQuotB2
end H
end PadicSections
