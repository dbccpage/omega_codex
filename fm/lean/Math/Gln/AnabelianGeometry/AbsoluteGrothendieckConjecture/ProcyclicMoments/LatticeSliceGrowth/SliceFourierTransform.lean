import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.LatticeSliceGrowth.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.LatticeCellBound.FourierBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.PadicFourierExpansion.AdditiveCharacter

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.D AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_le_one_of_inPadicInt {y : ℂ_[p]} (h : InPadicInt p y) : ‖y‖ ≤ 1 := by
  obtain ⟨z, rfl⟩ := h
  rw [norm_algebraMap']
  exact z.norm_le_one

theorem sliceFourierBound_holds : SliceFourierBound p := by
  intro ι _ μ s s'' k C₀ m y₀ g hFZ hg ψ hψ0 hψ
  obtain ⟨e, he⟩ := (d_D1_thm : D1_Cut p)
  obtain ⟨-, -, hen, -, hsum⟩ := (addCharIntegerKernelFacts_holds : AddCharIntegerKernelFacts p) e he
  set N1 := k + m with hN1
  set N2 := C₀ + m with hN2
  let l1 : ℕ → Lat p ι →ₗ[ℤ_[p]] ℤ_[p] := fun j => j • s
  let l2 : ℕ → Lat p ι →ₗ[ℤ_[p]] ℤ_[p] := fun j => j • s''
  let c1 : ℕ → ℂ_[p] := fun j => e ((j : ℚ_[p]) * (-1 / (p : ℚ_[p]) ^ N1))
  let c2 : ℕ → ℂ_[p] := fun j => e ((j : ℚ_[p]) * (-((y₀ : ℚ_[p])) / (p : ℚ_[p]) ^ N2))
  let C : ℂ_[p] := (((p ^ N1 : ℕ) : ℂ_[p]))⁻¹ * (((p ^ N2 : ℕ) : ℂ_[p]))⁻¹
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key : ∀ x, g x = C * (∑ j ∈ Finset.range (p ^ N1), c1 j * linearFormCharacter he (l1 j) N1 x) *
      (∑ j ∈ Finset.range (p ^ N2), c2 j * linearFormCharacter he (l2 j) N2 x) := by
    intro x
    have e1 : ∀ j : ℕ, c1 j * linearFormCharacter he (l1 j) N1 x =
        e ((j : ℚ_[p]) * (((s x - 1 : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ N1)) := by
      intro j
      rw [linearFormCharacter_apply, ← he.1]
      congr 1
      simp only [l1, LinearMap.smul_apply, nsmul_eq_mul]
      push_cast; ring
    have e2 : ∀ j : ℕ, c2 j * linearFormCharacter he (l2 j) N2 x =
        e ((j : ℚ_[p]) * (((s'' x - y₀ : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ N2)) := by
      intro j
      rw [linearFormCharacter_apply, ← he.1]
      congr 1
      simp only [l2, LinearMap.smul_apply, nsmul_eq_mul]
      push_cast; ring
    simp_rw [e1, e2]
    have c1' : ‖(p : ℚ_[p]) ^ N1 * (((s x - 1 : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ N1)‖ ≤ 1 := by
      rw [mul_div_cancel₀ _ (pow_ne_zero _ hp0)]
      exact PadicInt.norm_le_one _
    have c2' : ‖(p : ℚ_[p]) ^ N2 * (((s'' x - y₀ : ℤ_[p]) : ℚ_[p]) / (p : ℚ_[p]) ^ N2)‖ ≤ 1 := by
      rw [mul_div_cancel₀ _ (pow_ne_zero _ hp0)]
      exact PadicInt.norm_le_one _
    rw [hsum N1 _ c1', hsum N2 _ c2']
    have hq1 : ((p ^ N1 : ℕ) : ℂ_[p]) ≠ 0 := by
      exact_mod_cast pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    have hq2 : ((p ^ N2 : ℕ) : ℂ_[p]) ≠ 0 := by
      exact_mod_cast pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    by_cases h1 : ‖s x - 1‖ ≤ InvPrimePow₂ p N1
    · by_cases h2 : ‖s'' x - y₀‖ ≤ InvPrimePow₂ p N2
      · rw [if_pos ((a_div_le_one _ N1).2 h1), if_pos ((a_div_le_one _ N2).2 h2),
          (hg x).1 ⟨h1, h2⟩]
        simp only [C]
        field_simp
      · rw [if_neg (fun h => h2 ((a_div_le_one _ N2).1 h)), mul_zero,
          (hg x).2 (fun h => h2 h.2)]
    · rw [if_neg (fun h => h1 ((a_div_le_one _ N1).1 h)), mul_zero, zero_mul,
        (hg x).2 (fun h => h1 h.1)]
  have hfun : g * ψ = C • ∑ j ∈ Finset.range (p ^ N1), ∑ j' ∈ Finset.range (p ^ N2),
      (c1 j * c2 j') • (linearFormCharacter he (l1 j) N1 * linearFormCharacter he (l2 j') N2 * ψ) := by
    ext x
    rw [LocallyConstant.mul_apply, LocallyConstant.smul_apply, d_sum_apply, key x]
    simp only [d_sum_apply, LocallyConstant.smul_apply, LocallyConstant.mul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    first
    | (apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro j' _; ring)
    | (rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl;
       intro j' _; ring)
  have hC : (p : ℂ_[p]) ^ (2 * m + k + C₀) * C = 1 := by
    simp only [C]
    push_cast
    rw [show 2 * m + k + C₀ = N1 + N2 by omega, pow_add]
    have h1 : (p : ℂ_[p]) ^ N1 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    have h2 : (p : ℂ_[p]) ^ N2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    field_simp
  have hS : ‖∑ j ∈ Finset.range (p ^ N1), ∑ j' ∈ Finset.range (p ^ N2),
      c1 j * c2 j' * μ (linearFormCharacter he (l1 j) N1 * linearFormCharacter he (l2 j') N2 * ψ)‖ ≤ 1 := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro j _
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro j' _
    rw [norm_mul, norm_mul, hen, hen, one_mul, one_mul]
    apply norm_le_one_of_inPadicInt
    apply hFZ
    · simp only [LocallyConstant.mul_apply, linearFormCharacter_zero, hψ0, mul_one]
    · intro x y
      simp only [LocallyConstant.mul_apply, linearFormCharacter_add, hψ]
      ring
  rw [hfun, map_smul, map_sum, smul_eq_mul, ← mul_assoc, hC, one_mul]
  simp_rw [map_sum, map_smul, smul_eq_mul]
  exact hS

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.LatticeSliceGrowth
