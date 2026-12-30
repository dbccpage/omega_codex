import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PivotFunctions.Statement
import Gln.AnabelianGeometry.Foundations.Curves.PolarGaps.FinitelyManyGaps
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace LeadingPivotNormComparison
theorem le_one_of {l : ℕ} [Fact l.Prime] {x y : ℂ_[l]} (h : ‖x - y‖ < 1) (hy : ‖y‖ ≤ 1) : ‖x‖ ≤ 1 := by
  have := (ul_padicComplex l).1
  have h2 := IsUltrametricDist.norm_add_le_max (x - y) y
  rw [sub_add_cancel] at h2
  exact h2.trans (max_le h.le hy)
theorem lt_one_of {l : ℕ} [Fact l.Prime] {x y : ℂ_[l]} (h : ‖x - y‖ < 1) (hy : ‖y‖ < 1) : ‖x‖ < 1 := by
  have := (ul_padicComplex l).1
  have h2 := IsUltrametricDist.norm_add_le_max (x - y) y
  rw [sub_add_cancel] at h2
  exact lt_of_le_of_lt h2 (max_lt h hy)
theorem eq_one_of {l : ℕ} [Fact l.Prime] {x y : ℂ_[l]} (h : ‖x - y‖ < 1) (hy : ‖y‖ = 1) : ‖x‖ = 1 := by
  rw [← hy]; exact FinitenessOfGaps.norm_eq_of_sub x y (by rw [hy]; exact h)
end LeadingPivotNormComparison
theorem pivotIsLeadingPivot_of (hLF : ReductionLiftBoundedPole) (hCe : DiscOrdersSumDegree) (hEl : PivotWitnessSmallCoeffs) (hPc : ClearPolesInDiscs) (hBx : SmallPolarReductionRegular) (hRd : EqualReductionCongruentExpansion) : PivotIsLeadingPivot := by
  intro l _ Ω κ F _ _ _ _ b M k τ hG r X hFin
  obtain ⟨m₁, hm₁⟩ := hLF l Ω κ F b M hG
  have hord := (hCe l Ω κ F b M k τ hG r X).1
  refine ⟨max m₁ (hFin.toFinset.sup (fun q => q.2 + 1)), fun m hm p hp hpm => ?_⟩
  obtain ⟨a, aA, a1, ap, aky, apv⟩ := hEl l Ω κ F b M k τ hG r X p hp
  obtain ⟨a', a'I, a'N, a'c⟩ := hPc l Ω κ F b M k τ hG r X a aA a1
  have cl1 : ∀ j n, ‖X.e a' j n‖ ≤ 1 := fun j n => LeadingPivotNormComparison.le_one_of (a'c j n) (a1 j n)
  have hbox : ∀ p' : PolarIndex r, m * DiscOrderInverseParameter X p'.1 < p'.2 + 1 → ‖po (X.e a') p'‖ < 1 := by
    intro p' hp'
    refine LeadingPivotNormComparison.lt_one_of (a'c _ _) ?_
    by_cases hpv : p' ∈ PivotSet X
    · refine apv p' hpv ?_
      rintro rfl; omega
    · exfalso
      have hmem : p' ∈ hFin.toFinset := hFin.mem_toFinset.2 hpv
      have h1 : p'.2 + 1 ≤ hFin.toFinset.sup (fun q => q.2 + 1) := Finset.le_sup (f := fun q : PolarIndex r => q.2 + 1) hmem
      have h2 : hFin.toFinset.sup (fun q => q.2 + 1) ≤ m := le_trans (le_max_right _ _) hm
      have h3 : m ≤ m * DiscOrderInverseParameter X p'.1 := Nat.le_mul_of_pos_right m (hord p'.1).1
      omega
  have hred := hBx l Ω κ F b M k τ hG r X m a' a'I cl1 hbox
  obtain ⟨f, fN, fr, fP⟩ := hm₁ m (le_trans (le_max_left _ _) hm) a' a'I hred
  have fc := hRd l Ω κ F b M k τ hG r X f a' fN a'N fr
  refine ⟨f, ⟨fun Q hQ => (fP Q).1 hQ, fun Q hQ => ?_⟩, fun j i => LeadingPivotNormComparison.le_one_of (fc j i) (cl1 j i), ?_, ?_⟩
  · have h := (fP Q).2 hQ
    rwa [div_eq_mul_inv, ← inv_pow, mul_comm]
  · exact LeadingPivotNormComparison.eq_one_of (fc _ _) (LeadingPivotNormComparison.eq_one_of (a'c _ _) ap)
  · intro p' hp'
    exact LeadingPivotNormComparison.lt_one_of (fc _ _) (LeadingPivotNormComparison.lt_one_of (a'c _ _) (aky p' hp'))
end PadicSections.G.LocalCurveModels
