import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.Exponentials

namespace AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
open AbsoluteGrothendieck.T0 MvPowerSeries
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

theorem add_pow_div [CharZero CC] (a b : CC) (n : ℕ) :
    (a + b) ^ n / (n.factorial : CC) =
      ∑ k ∈ Finset.HasAntidiagonal.antidiagonal n, a ^ k.1 / (k.1.factorial : CC) * (b ^ k.2 / (k.2.factorial : CC)) := by
  rw [add_pow, Finset.sum_div, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.cast_choose CC hk']
  have h1 : (k.factorial : CC) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have h2 : ((n - k).factorial : CC) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have h3 : (n.factorial : CC) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp

theorem expSeries_add [CharZero CC] (y z : Fin (m + 1) → CC) : ex (y + z) = ex y * ex z := by
  ext I
  rw [coeff_mul, coeff_expSeries]
  simp only [Pi.add_apply, add_pow_div]
  rw [Finset.prod_univ_sum]
  symm
  refine Finset.sum_nbij' (fun x i => (x.1 i, x.2 i))
    (fun g => (Finsupp.equivFunOnFinite.symm fun i => (g i).1, Finsupp.equivFunOnFinite.symm fun i => (g i).2))
    (fun x hx => Fintype.mem_piFinset.mpr fun i => Finset.HasAntidiagonal.mem_antidiagonal.mpr (by
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx]; rfl))
    (fun g hg => Finset.HasAntidiagonal.mem_antidiagonal.mpr (by
      ext i
      exact Finset.HasAntidiagonal.mem_antidiagonal.mp (Fintype.mem_piFinset.mp hg i)))
    (fun x _ => Prod.ext (Finsupp.ext fun _ => rfl) (Finsupp.ext fun _ => rfl))
    (fun g _ => funext fun _ => rfl) ?_
  intro x _
  rw [coeff_expSeries, coeff_expSeries, ← Finset.prod_mul_distrib]

theorem expSeries_neg_mul_self [CharZero CC] (y : Fin (m + 1) → CC) : ex (-y) * ex y = 1 := by
  rw [← expSeries_add, neg_add_cancel, expSeries_zero₂]

theorem ex_isUnit [CharZero CC] (y : Fin (m + 1) → CC) : IsUnit (ex y) :=
  ⟨⟨ex y, ex (-y), by rw [mul_comm, expSeries_neg_mul_self], expSeries_neg_mul_self y⟩, rfl⟩

theorem expSeries_ne_zero₂ [CharZero CC] (y : Fin (m + 1) → CC) : ex y ≠ 0 := (ex_isUnit y).ne_zero

theorem expSeries_sum [CharZero CC] {ι : Type} (s : Finset ι) (y : ι → Fin (m + 1) → CC) :
    ex (∑ j ∈ s, y j) = ∏ j ∈ s, ex (y j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using expSeries_zero₂
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, expSeries_add, ih]

theorem expSeries_nsmul [CharZero CC] (y : Fin (m + 1) → CC) (n : ℕ) : ex (n • y) = ex y ^ n := by
  induction n with
  | zero => simpa using expSeries_zero₂
  | succ k ih => rw [succ_nsmul, expSeries_add, ih, pow_succ]

theorem coeff_seriesTwist (γ : CC →+* CC) (u : Fin (m + 1) → CC) (f : PS m CC) (I : Fin (m + 1) →₀ ℕ) :
    coeff I (tw γ u f) = (∏ i, u i ^ I i) * γ (coeff I f) := rfl

theorem seriesTwist_add (γ : CC →+* CC) (u : Fin (m + 1) → CC) (f g : PS m CC) :
    tw γ u (f + g) = tw γ u f + tw γ u g := by
  ext I
  simp only [coeff_seriesTwist, map_add, mul_add]

theorem seriesTwist_one (γ : CC →+* CC) (u : Fin (m + 1) → CC) : tw γ u (1 : PS m CC) = 1 := by
  ext I
  rw [coeff_seriesTwist, coeff_one]
  split_ifs with hI
  · subst hI; simp
  · simp

theorem seriesTwist_zero (γ : CC →+* CC) (u : Fin (m + 1) → CC) : tw γ u (0 : PS m CC) = 0 := by
  ext I
  simp [coeff_seriesTwist]

theorem seriesTwist_mul (γ : CC →+* CC) (u : Fin (m + 1) → CC) (f g : PS m CC) :
    tw γ u (f * g) = tw γ u f * tw γ u g := by
  ext I
  simp only [coeff_seriesTwist, coeff_mul, map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx]
  simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

def seriesTwistRingHom (γ : CC →+* CC) (u : Fin (m + 1) → CC) : PS m CC →+* PS m CC where
  toFun := tw γ u
  map_one' := seriesTwist_one γ u
  map_mul' := seriesTwist_mul γ u
  map_zero' := seriesTwist_zero γ u
  map_add' := seriesTwist_add γ u

theorem seriesTwistRingHom_apply (γ : CC →+* CC) (u : Fin (m + 1) → CC) (f : PS m CC) : seriesTwistRingHom γ u f = tw γ u f := rfl

theorem twist_seriesEuler_comm (γ : CC →+* CC) (u : Fin (m + 1) → CC) (w : Fin (m + 1) → ℤ) (f : PS m CC) :
    tw γ u (WeightedEulerOperator w f) = WeightedEulerOperator w (tw γ u f) := by
  ext I
  simp only [coeff_seriesTwist, coeff_seriesEuler, map_mul, map_intCast]
  ring

theorem seriesTwist_C (γ : CC →+* CC) (u : Fin (m + 1) → CC) (c : CC) : tw γ u (C c : PS m CC) = C (γ c) := by
  ext I
  rw [coeff_seriesTwist, coeff_C, coeff_C]
  split_ifs with hI
  · subst hI; simp
  · simp

theorem seriesTwist_X (γ : CC →+* CC) (u : Fin (m + 1) → CC) (i : Fin (m + 1)) :
    tw γ u (X i : PS m CC) = C (u i) * X i := by
  classical
  ext I
  rw [coeff_seriesTwist, coeff_C_mul, coeff_X]
  split_ifs with hI
  · subst hI
    rw [map_one, mul_one, mul_one, Finset.prod_eq_single i (fun j _ hj => by simp [Finsupp.single_apply, hj.symm])
      (by simp)]
    simp
  · simp

end
end AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf
