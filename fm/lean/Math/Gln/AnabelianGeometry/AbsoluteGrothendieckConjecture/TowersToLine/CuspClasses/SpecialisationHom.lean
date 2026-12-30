import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Statement

namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem aeval_mul_const_of_isHomogeneous {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] {n k : ℕ} (y : Fin n → Ω) (c : Ω)
    {f : MvPolynomial (Fin n) ℂ_[p]} (hf : f.IsHomogeneous k) :
    MvPolynomial.aeval (fun j => y j * c) f = MvPolynomial.aeval y f * c ^ k := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h1 : ∑ i, m i = k := by
    have h2 := hf (MvPolynomial.mem_support_iff.mp hm)
    rw [← h2, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1, mul_assoc]

theorem spec_ker {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] {n : ℕ} {y y' : Fin n → Ω} (h : Spec p y y') {j0 : Fin n}
    (h0 : y j0 ≠ 0) (h0' : y' j0 ≠ 0) (P : MvPolynomial (Fin n) ℂ_[p])
    (hP : MvPolynomial.aeval (fun j => y j * (y j0)⁻¹) P = 0) :
    MvPolynomial.aeval (fun j => y' j * (y' j0)⁻¹) P = 0 := by
  let f : MvPolynomial (Fin n) ℂ_[p] := ∑ k ∈ Finset.range (P.totalDegree + 1),
    MvPolynomial.homogeneousComponent k P * MvPolynomial.X j0 ^ (P.totalDegree - k)
  have hf : f.IsHomogeneous P.totalDegree := MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => by
    have h1 := (MvPolynomial.homogeneousComponent_isHomogeneous k P).mul
      (MvPolynomial.isHomogeneous_X_pow (R := ℂ_[p]) j0 (P.totalDegree - k))
    rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))] at h1
  have he : ∀ u : Fin n → Ω, u j0 = 1 → MvPolynomial.aeval u f = MvPolynomial.aeval u P := fun u hu => by
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent P]
    simp only [f, map_sum, map_mul, map_pow, MvPolynomial.aeval_X, hu, one_pow, mul_one]
  rw [← he _ (mul_inv_cancel₀ h0), aeval_mul_const_of_isHomogeneous y _ hf] at hP
  rw [← he _ (mul_inv_cancel₀ h0'), aeval_mul_const_of_isHomogeneous y' _ hf,
    h _ f hf ((mul_eq_zero.mp hP).resolve_right (pow_ne_zero _ (inv_ne_zero h0))), zero_mul]

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem exists_algHom_ratios_of_spec_of_spec (Ω : Type) [Field Ω] [Algebra ℂ_[p] Ω] (n : ℕ) (y y' : Fin n → Ω) (hy : y ≠ 0) (_ : y' ≠ 0)
    (h : Spec p y y') (h' : Spec p y' y) : ∃ φ : L0.Rat p y →ₐ[ℂ_[p]] Ω,
      ∀ (j k : Fin n) (r : L0.Rat p y), (r : Ω) = y j / y k → φ r = y' j / y' k := by
  obtain ⟨j0, h0⟩ := Function.ne_iff.mp hy
  replace h0 : y j0 ≠ 0 := h0
  have hz : ∀ j, y j = 0 ↔ y' j = 0 := fun j =>
    ⟨fun a => by simpa using h 1 _ (MvPolynomial.isHomogeneous_X _ j) (by simpa using a),
      fun a => by simpa using h' 1 _ (MvPolynomial.isHomogeneous_X _ j) (by simpa using a)⟩
  have h0' : y' j0 ≠ 0 := fun a => h0 ((hz j0).mpr a)
  let u : Fin n → Ω := fun j => y j * (y j0)⁻¹
  let u' : Fin n → Ω := fun j => y' j * (y' j0)⁻¹
  let e := Ideal.quotientKerEquivRange (MvPolynomial.aeval (R := ℂ_[p]) u)
  let g0 : (MvPolynomial (Fin n) ℂ_[p] ⧸ RingHom.ker (MvPolynomial.aeval (R := ℂ_[p]) u)) →ₐ[ℂ_[p]] Ω :=
    Ideal.Quotient.liftₐ _ (MvPolynomial.aeval u') fun P hP => spec_ker h h0 h0' P hP
  let g : Algebra.adjoin ℂ_[p] (Set.range u) →ₐ[ℂ_[p]] Ω :=
    (g0.comp e.symm.toAlgHom).comp (Subalgebra.inclusion (Algebra.adjoin_range_eq_range_aeval ℂ_[p] u).le)
  have hg : ∀ (P : MvPolynomial (Fin n) ℂ_[p]) (a : Algebra.adjoin ℂ_[p] (Set.range u)),
      (a : Ω) = MvPolynomial.aeval u P → g a = MvPolynomial.aeval u' P := fun P a ha => by
    have h1 : Subalgebra.inclusion (Algebra.adjoin_range_eq_range_aeval ℂ_[p] u).le a = e (Ideal.Quotient.mk _ P) :=
      Subtype.ext ha
    change g0 (e.symm (Subalgebra.inclusion (Algebra.adjoin_range_eq_range_aeval ℂ_[p] u).le a)) = _
    rw [h1, e.symm_apply_apply]
    rfl
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨P, hP⟩ := (Algebra.adjoin_range_eq_range_aeval ℂ_[p] u).le a.2
    rw [hg P a hP.symm] at ha
    exact Subtype.ext (hP.symm.trans (spec_ker h' h0' h0 P ha))
  have hle : L0.Rat p y ≤ IntermediateField.adjoin ℂ_[p] (Set.range u) := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨j, k, rfl⟩
    have : y j / y k = u j / u k := (mul_div_mul_right _ _ (inv_ne_zero h0)).symm
    rw [this]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩)
  let ψ : IntermediateField.adjoin ℂ_[p] (Set.range u) →ₐ[ℂ_[p]] Ω := IsFractionRing.liftAlgHom hinj
  have hψ : ∀ j, ψ ⟨u j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩ = u' j := fun j => by
    have h1 := hg (MvPolynomial.X j) ⟨u j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ (by simp)
    rw [MvPolynomial.aeval_X] at h1
    rw [← h1]
    exact IsFractionRing.lift_algebraMap hinj (⟨u j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : Algebra.adjoin ℂ_[p] (Set.range u))
  refine ⟨ψ.comp (IntermediateField.inclusion hle), fun j k r hr => ?_⟩
  have h1 : IntermediateField.inclusion hle r = ⟨u j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩ /
      ⟨u k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩ :=
    Subtype.ext (hr.trans (mul_div_mul_right _ _ (inv_ne_zero h0)).symm)
  rw [AlgHom.comp_apply, h1, map_div₀, hψ, hψ]
  exact mul_div_mul_right _ _ (inv_ne_zero h0')

end
end AbsoluteGrothendieck.TowerFormsPoints.KY
