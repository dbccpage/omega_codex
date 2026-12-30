import Gln.ForMathlib.LinearAlgebra.Determinant.Bounds
later_mathlib

namespace MvPolynomial

section Semiring

variable {R σ τ : Type*} [CommSemiring R]

open Classical in
theorem support_subset_finsupp_range [Fintype σ] {p : MvPolynomial σ R} {D : ℕ}
    (hD : p.totalDegree ≤ D) : p.support ⊆ Finset.univ.finsupp fun _ ↦ Finset.range (D + 1) :=
  fun _ ha ↦ Finset.mem_finsupp_iff.2 ⟨Finset.subset_univ _, fun i _ ↦
    Finset.mem_range_succ_iff.2 <|
      (p.monomial_le_degreeOf i ha).trans ((p.degreeOf_le_totalDegree i).trans hD)⟩

theorem card_support_le_pow_of_totalDegree_le [Fintype σ] {p : MvPolynomial σ R} {D : ℕ}
    (hD : p.totalDegree ≤ D) : p.support.card ≤ (D + 1) ^ Fintype.card σ := by
  simpa using Finset.card_le_card (support_subset_finsupp_range hD)

theorem exists_finset_card_le_of_totalDegree_le [Fintype σ] (C : Finset R) (κ : ℕ) :
    ∃ T : Finset (MvPolynomial σ R), T.card ≤ C.card ^ (κ + 1) ^ Fintype.card σ ∧
      ∀ f : MvPolynomial σ R, f.totalDegree ≤ κ → (∀ α, f.coeff α ∈ C) → f ∈ T := by
  classical
  let exponents : Finset (σ →₀ ℕ) := Finset.univ.finsupp fun _ => Finset.range (κ + 1)
  refine ⟨(exponents.finsupp fun _ => C).image AddMonoidAlgebra.ofCoeff,
    Finset.card_image_le.trans (by simp [exponents]), fun f degree_le coeff_mem => ?_⟩
  exact Finset.mem_image.2 ⟨AddMonoidAlgebra.coeff f, Finset.mem_finsupp_iff.2
    ⟨support_subset_finsupp_range degree_le, fun α _ => coeff_mem α⟩, rfl⟩

theorem totalDegree_aeval_le_mul {S : Type*} [CommSemiring S] [Algebra R S]
    {f : σ → MvPolynomial τ S} {n : ℕ} (hf : ∀ i, (f i).totalDegree ≤ n) (p : MvPolynomial σ R) :
    (aeval f p).totalDegree ≤ p.totalDegree * n := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun a ha ↦ ?_
  calc (algebraMap R _ (p.coeff a) * ∏ i ∈ a.support, f i ^ a i).totalDegree
      ≤ ∑ i ∈ a.support, (f i ^ a i).totalDegree := by
        grw [← Algebra.smul_def, totalDegree_smul_le, totalDegree_finsetProd]
    _ ≤ ∑ i ∈ a.support, a i * n := by
        gcongr with i
        grw [totalDegree_pow, hf]
    _ ≤ p.totalDegree * n := by
        rw [← Finset.sum_mul]
        exact Nat.mul_le_mul_right n (le_totalDegree ha)

theorem totalDegree_pderiv_le (i : σ) (p : MvPolynomial σ R) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  refine Finset.sup_le fun a ha ↦ (Finsupp.degree_mono le_self_add).trans
    (le_totalDegree (s := a + .single i 1) ?_)
  rw [mem_support_iff, coeff_pderiv] at ha
  exact mem_support_iff.2 (left_ne_zero_of_mul ha)

end Semiring

variable {R σ ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι (MvPolynomial σ R)} {D : ι → ℕ}

theorem totalDegree_det_le (hA : ∀ i j, (A i j).totalDegree ≤ D i) : A.det.totalDegree ≤
    ∑ i, D i := by
  rw [Matrix.det_apply]
  refine totalDegree_finsetSum_le fun π _ ↦ ?_
  calc (π.sign • ∏ i, A (π i) i).totalDegree
      ≤ (∏ i, A (π i) i).totalDegree := totalDegree_smul_le (π.sign : ℤ) _
    _ ≤ ∑ i, (A (π i) i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i, D i := by grw [hA, Equiv.sum_comp π D]

end MvPolynomial
