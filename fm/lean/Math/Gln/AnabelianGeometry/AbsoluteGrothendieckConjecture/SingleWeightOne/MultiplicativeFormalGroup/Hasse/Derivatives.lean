import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Defs

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open MvPowerSeries Finset

noncomputable section

theorem multi_index_chu_vandermonde {n : ℕ} (I U V : Fin n →₀ ℕ) :
    ∑ x ∈ antidiagonal I, ∏ i, ((U i).choose (x.1 i) * (V i).choose (x.2 i)) =
      ∏ i, (U i + V i).choose (I i) := by
  classical
  simp_rw [Nat.add_choose_eq]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_nbij' (fun x => fun i => (x.1 i, x.2 i))
      (fun y => (Finsupp.equivFunOnFinite.symm fun i => (y i).1,
        Finsupp.equivFunOnFinite.symm fun i => (y i).2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.HasAntidiagonal.mem_antidiagonal, ← hx]
    rfl
  · intro y hy
    rw [Fintype.mem_piFinset] at hy
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    ext i
    have := hy i
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at this
    simpa using this
  · intro x _
    ext i <;> simp
  · intro y _
    funext i
    simp
  · intro x _
    rfl

def mvHasseDerivCommRing {R : Type*} [CommRing R] {n : ℕ} (I : Fin n →₀ ℕ) (f : MvPowerSeries (Fin n) R) :
    MvPowerSeries (Fin n) R :=
  fun J => (∏ i, (((J i + I i).choose (I i) : ℕ) : R)) * coeff (J + I) f

theorem coeff_hs {R : Type*} [CommRing R] {n : ℕ} (I J : Fin n →₀ ℕ)
    (f : MvPowerSeries (Fin n) R) :
    coeff J (mvHasseDerivCommRing I f) = (∏ i, (((J i + I i).choose (I i) : ℕ) : R)) * coeff (J + I) f := rfl

theorem choose_prod_zero {n : ℕ} {A U : Fin n →₀ ℕ} (h : ¬ A ≤ U) :
    ∏ i, (U i).choose (A i) = 0 := by
  rw [Finsupp.le_def] at h
  push_neg at h
  obtain ⟨i, hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hi)

theorem mvHasseDerivCommRing_mul {R : Type*} [CommRing R] {n : ℕ} (I : Fin n →₀ ℕ)
    (f g : MvPowerSeries (Fin n) R) :
    mvHasseDerivCommRing I (f * g) = ∑ x ∈ antidiagonal I, mvHasseDerivCommRing x.1 f * mvHasseDerivCommRing x.2 g := by
  classical
  ext J
  rw [coeff_hs, coeff_mul, map_sum]
  simp_rw [coeff_mul, coeff_hs]
  have key : ∀ x ∈ antidiagonal I,
      ∑ q ∈ antidiagonal J, (∏ i, (((q.1 i + x.1 i).choose (x.1 i) : ℕ) : R)) *
          coeff (q.1 + x.1) f * ((∏ i, (((q.2 i + x.2 i).choose (x.2 i) : ℕ) : R)) *
          coeff (q.2 + x.2) g) =
        ∑ p ∈ antidiagonal (J + I), ((∏ i, ((p.1 i).choose (x.1 i) * (p.2 i).choose (x.2 i) : ℕ) : ℕ) : R) *
          (coeff p.1 f * coeff p.2 g) := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hval : ∀ q : (Fin n →₀ ℕ) × (Fin n →₀ ℕ),
        (∏ i, (((q.1 i + x.1 i).choose (x.1 i) : ℕ) : R)) *
          coeff (q.1 + x.1) f * ((∏ i, (((q.2 i + x.2 i).choose (x.2 i) : ℕ) : R)) *
          coeff (q.2 + x.2) g) =
        ((∏ i, (((q.1 + x.1) i).choose (x.1 i) * ((q.2 + x.2) i).choose (x.2 i) : ℕ) : ℕ) : R) *
          (coeff (q.1 + x.1) f * coeff (q.2 + x.2) g) := by
      intro q
      simp only [Nat.cast_prod, Nat.cast_mul, Finsupp.add_apply]
      rw [Finset.prod_mul_distrib]
      ring
    have hsplit : ∀ A B U V : Fin n →₀ ℕ,
        (∏ i, ((U i).choose (A i) * (V i).choose (B i) : ℕ)) =
          (∏ i, (U i).choose (A i)) * ∏ i, (V i).choose (B i) := fun _ _ _ _ =>
      Finset.prod_mul_distrib
    refine Finset.sum_bij_ne_zero (fun q _ _ => (q.1 + x.1, q.2 + x.2)) ?_ ?_ ?_ ?_
    · intro q hq _
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq ⊢
      rw [add_add_add_comm, hq, hx]
    · intro q1 _ _ q2 _ _ h
      simp only [Prod.mk.injEq, add_left_inj] at h
      exact Prod.ext h.1 h.2
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h1 : x.1 ≤ p.1 := by
        by_contra h
        apply hne
        rw [hsplit, choose_prod_zero h]
        simp
      have h2 : x.2 ≤ p.2 := by
        by_contra h
        apply hne
        rw [hsplit, choose_prod_zero h]
        simp
      have e1 := tsub_add_cancel_of_le h1
      have e2 := tsub_add_cancel_of_le h2
      refine ⟨(p.1 - x.1, p.2 - x.2), ?_, ?_, ?_⟩
      · rw [Finset.HasAntidiagonal.mem_antidiagonal]
        have : (p.1 - x.1) + (p.2 - x.2) + (x.1 + x.2) = J + (x.1 + x.2) := by
          rw [add_add_add_comm, e1, e2, hp, hx]
        exact add_right_cancel this
      · rw [hval]
        simp only [e1, e2]
        exact hne
      · simp only [e1, e2]
    · intro q _ _
      exact hval q
  rw [Finset.sum_congr rfl key, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← Finset.sum_mul, ← Nat.cast_sum, multi_index_chu_vandermonde, Nat.cast_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show p.1 i + p.2 i = J i + I i from by rw [← Finsupp.add_apply, hp, Finsupp.add_apply]]

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
