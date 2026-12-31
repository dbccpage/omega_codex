import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.ExistenceSymmetry

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
open MvPolynomial AbsoluteGrothendieck.L0
noncomputable section

theorem aeval_pointLinearForm {K Ω : Type} [Field K] [CommRing Ω] [Algebra K Ω] {n : ℕ} (y : Fin n → K) (x : Fin n → Ω) :
    aeval x (pointLinearForm y) = ∑ j, algebraMap K Ω (y j) * x j := by
  simp [pointLinearForm]

theorem isHomogeneous_pointLinearForm {K : Type} [Field K] {n : ℕ} (y : Fin n → K) : (pointLinearForm y).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro j _
  simpa using (isHomogeneous_C (Fin n) (y j)).mul (isHomogeneous_X K j)

theorem exists_coordinate_basis_of_span {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {n : ℕ} (t : Fin n → Ω) :
    ∃ (m : ℕ) (τ : Fin m → Fin n → K),
      (∀ z : Fin n → K, ∑ j, t j * algebraMap K Ω (z j) = 0 → ∀ b, ∑ j, τ b j * z j = 0) ∧
      (∀ y' : Fin n → Ω, (∀ b, ∑ j, algebraMap K Ω (τ b j) * y' j = 0) → ∑ j, t j * y' j = 0) := by
  let W := Submodule.span K (Set.range t)
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range t)
  let B := Module.finBasis K W
  let tt : Fin n → W := fun j => ⟨t j, Submodule.subset_span ⟨j, rfl⟩⟩
  refine ⟨_, fun b j => B.repr (tt j) b, fun z hz b => ?_, fun y' hy' => ?_⟩
  · have hv : (∑ j, z j • tt j : W) = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Submodule.coe_zero, ← hz]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Submodule.coe_smul, Algebra.smul_def, mul_comm]
    have := congrArg (fun v => B.repr v b) hv
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    rw [← this]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · have ht : ∀ j, t j = ∑ b, algebraMap K Ω (B.repr (tt j) b) * (B b : Ω) := fun j => by
      have := congrArg Subtype.val (B.sum_repr (tt j))
      rw [Submodule.coe_sum] at this
      rw [show t j = ((tt j : W) : Ω) from rfl, ← this]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Submodule.coe_smul, Algebra.smul_def]
    calc ∑ j, t j * y' j = ∑ j, ∑ b, (B b : Ω) * (algebraMap K Ω (B.repr (tt j) b) * y' j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ht j, Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_; ring
      _ = ∑ b, (B b : Ω) * ∑ j, algebraMap K Ω (B.repr (tt j) b) * y' j := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.mul_sum]
      _ = 0 := Finset.sum_eq_zero fun b _ => by rw [hy' b, mul_zero]

theorem exists_general_point_avoiding {K : Type} [Field K] [Infinite K] {n : ℕ} (Ch : MvPolynomial (Fin n ⊕ Fin n) K)
    (hCh : Ch ≠ 0) (Q : Finset (Fin n → K)) :
    ∃ w : Fin n → K, substFirstVars Ch w ≠ 0 ∧ ∀ q ∈ Q, q ≠ 0 → ∑ j, w j * q j ≠ 0 := by
  classical
  have hE : iteratedPolynomialEquiv Ch ≠ 0 := fun h => hCh (iteratedPolynomialEquiv.injective (by rw [h, map_zero]))
  obtain ⟨μ, hμ⟩ := ne_zero_iff.mp hE
  let F := coeff μ (iteratedPolynomialEquiv Ch) * ∏ q ∈ Q.filter (· ≠ 0), pointLinearForm q
  have hF : F ≠ 0 := mul_ne_zero hμ (Finset.prod_ne_zero_iff.mpr fun q hq =>
    (lin_prime q (Finset.mem_filter.mp hq).2).ne_zero)
  obtain ⟨w, hw⟩ : ∃ w, eval w F ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hF (MvPolynomial.funext fun x => by rw [hc x, map_zero])
  simp only [F, map_mul, map_prod, eval_pointLinearForm] at hw
  refine ⟨w, fun h0 => ?_, fun q hq hq0 => ?_⟩
  · have := coeff_substFirstVars Ch w μ
    rw [h0, coeff_zero] at this
    exact (mul_ne_zero_iff.mp hw).1 (this.symm.trans rfl ▸ rfl)
  · exact Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hw).2 q (Finset.mem_filter.mpr ⟨hq, hq0⟩)

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
