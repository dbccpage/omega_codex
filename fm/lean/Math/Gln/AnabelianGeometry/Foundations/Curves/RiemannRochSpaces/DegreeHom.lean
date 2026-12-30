import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRochSpaces.Statement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
section H
variable {K F : Type} [Field K] [Field F] [Algebra K F]
theorem isDivOf_mul_add₁₀ {x y : F} {Ex Ey : HDiv K F} (hx : IsDivOf K F x Ex) (hy : IsDivOf K F y Ey) : IsDivOf K F (x * y) (Ex + Ey) := by
  intro V t ht
  rw [map_mul, hx V t ht, hy V t ht, Finsupp.add_apply, zpow_add₀ (valuation_ne_zero_of_isUnif₄ ht)]
theorem isDivOf_inv_neg₇ {x : F} {Ex : HDiv K F} (hx : IsDivOf K F x Ex) : IsDivOf K F x⁻¹ (-Ex) := by
  intro V t ht
  rw [map_inv₀, hx V t ht, Finsupp.neg_apply, zpow_neg]
def DivisorDegreeHom₂ : HDiv K F →+ ℤ where
  toFun := HDiv.deg
  map_zero' := by unfold HDiv.deg; exact Finsupp.sum_zero_index
  map_add' := divisor_deg_add₄
theorem divisor_deg_finset_sum₃ {ι : Type} (s : Finset ι) (f : ι → HDiv K F) : HDiv.deg (∑ i ∈ s, f i) = ∑ i ∈ s, HDiv.deg (f i) :=
  map_sum (DivisorDegreeHom₂ (K := K) (F := F)) f s
theorem divisor_deg_nsmul₂ (n : ℕ) (D : HDiv K F) : HDiv.deg (n • D) = n * HDiv.deg D := by
  have := map_nsmul (DivisorDegreeHom₂ (K := K) (F := F)) n D
  simpa [DivisorDegreeHom₂, nsmul_eq_mul] using this
theorem divisor_deg_zsmul₃ (n : ℤ) (D : HDiv K F) : HDiv.deg (n • D) = n * HDiv.deg D := by
  have := map_zsmul (DivisorDegreeHom₂ (K := K) (F := F)) n D
  simpa [DivisorDegreeHom₂, smul_eq_mul] using this
end H
section X
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r' : ℕ} {R Ω κ F' : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F'] [Algebra Ω F']
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {S' : Sv P r'} {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'} (X' : ModelInDiscsAtInfinity M' τ' S'.C)
theorem centreDivisor_apply_centre (hQ : Function.Injective fun j => X'.Q j 0) (j : Fin (r' + 1)) : D0 X' (X'.Q j 0) = 1 := by
  unfold D0
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; rw [if_neg]; exact fun h => hij (hQ h)
  · simp
theorem centreDivisor_apply_of_ne_centre {V : HPlace Ω F'} (hV : ∀ j, X'.Q j 0 ≠ V) : D0 X' V = 0 := by
  unfold D0
  rw [Finsupp.finsetSum_apply]
  simp [hV]
theorem deg_centreDivisor (hd : ∀ V : HPlace Ω F', V.deg = 1) : HDiv.deg (D0 X') = r' + 1 := by
  unfold D0
  rw [divisor_deg_finset_sum₃]
  simp [divisor_deg_single₃, hd]
theorem zero_mem_poleBoundedSpace (q : ℕ) : ExpansionIsSectionAtLevel X' q 0 := by
  unfold ExpansionIsSectionAtLevel IsTwistedSectionAtLevel
  simp only [map_zero, zero_mul]
  exact ⟨fun _ => zero_mem _, zero_mem _⟩
theorem sum_smul_single_centre_apply_centre (hQ : Function.Injective fun j => X'.Q j 0) (a : Fin (r' + 1) → ℤ) (j : Fin (r' + 1)) :
    (∑ i, a i • Finsupp.single (X'.Q i 0) (1 : ℤ)) (X'.Q j 0) = a j := by
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; rw [if_neg]; exact fun h => hij (hQ h)
  · simp
theorem sum_smul_single_centre_apply_of_ne (a : Fin (r' + 1) → ℤ) {V : HPlace Ω F'} (hV : ∀ j, X'.Q j 0 ≠ V) :
    (∑ i, a i • Finsupp.single (X'.Q i 0) (1 : ℤ)) V = 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [hV]
end X
end PadicSections.G.LocalCurveModels.Q
