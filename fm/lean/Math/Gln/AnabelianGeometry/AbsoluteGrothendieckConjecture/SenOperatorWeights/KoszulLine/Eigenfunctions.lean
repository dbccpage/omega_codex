import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.EulerOperator

namespace AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ}
  (L : LeafModule₂ p CC m h R f)

theorem k1_Th_apply (ψ : Fin R → LeafSeriesFractionField m CC) (r : Fin R) :
    L.LeafThetaConnection ψ r = EulerDerivationFractionField L.w (ψ r) - ∑ l, ψ l * ik (L.T l r) := rfl

theorem k1_Th_add (ψ φ : Fin R → LeafSeriesFractionField m CC) : L.LeafThetaConnection (ψ + φ) = L.LeafThetaConnection ψ + L.LeafThetaConnection φ := by
  funext r
  simp only [LeafModule₂.LeafThetaConnection, Pi.add_apply, fractionEuler_add₂, add_mul, Finset.sum_add_distrib]
  ring

theorem k1_Th_smul (x : LeafSeriesFractionField m CC) (ψ : Fin R → LeafSeriesFractionField m CC) : L.LeafThetaConnection (x • ψ) = EulerDerivationFractionField L.w x • ψ + x • L.LeafThetaConnection ψ := by
  funext r
  simp only [LeafModule₂.LeafThetaConnection, Pi.smul_apply, smul_eq_mul, Pi.add_apply, fractionEuler_mul₂, mul_assoc, ← Finset.mul_sum]
  ring

theorem k1_Th_zero : L.LeafThetaConnection (0 : Fin R → LeafSeriesFractionField m CC) = 0 := by
  funext r
  simp [LeafModule₂.LeafThetaConnection, fractionEuler_zero₂]

theorem k1_Th_neg (ψ : Fin R → LeafSeriesFractionField m CC) : L.LeafThetaConnection (-ψ) = -L.LeafThetaConnection ψ := by
  have h := k1_Th_add L ψ (-ψ)
  rw [add_neg_cancel, k1_Th_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem k1_Th_sub (ψ φ : Fin R → LeafSeriesFractionField m CC) : L.LeafThetaConnection (ψ - φ) = L.LeafThetaConnection ψ - L.LeafThetaConnection φ := by
  rw [sub_eq_add_neg, k1_Th_add, k1_Th_neg, sub_eq_add_neg]

theorem k1_Th_sum {ι : Type} (s : Finset ι) (ψ : ι → Fin R → LeafSeriesFractionField m CC) :
    L.LeafThetaConnection (∑ j ∈ s, ψ j) = ∑ j ∈ s, L.LeafThetaConnection (ψ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [k1_Th_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, k1_Th_add, ih]

theorem theta_mem_leafCoboundaries (hd : L.LeafThetaConnection L.dK ∈ L.W0) {ψ : Fin R → LeafSeriesFractionField m CC} (hψ : ψ ∈ L.W0) : L.LeafThetaConnection ψ ∈ L.W0 := by
  obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.mp hψ
  rw [k1_Th_smul]
  exact L.W0.add_mem (L.W0.smul_mem _ (Submodule.mem_span_singleton_self _)) (L.W0.smul_mem _ hd)

theorem seriesEuler_eigenfunction_iff [CharZero CC] (w : Fin (m + 1) → ℤ) (k : ℤ) (g : PS m CC) :
    WeightedEulerOperator w g = (k : CC) • g ↔ ∀ I : Fin (m + 1) →₀ ℕ, ∑ i, w i * (I i : ℤ) ≠ k → coeff I g = 0 := by
  constructor
  · intro hg I hI
    have h1 := congrArg (coeff I) hg
    rw [coeff_seriesEuler, coeff_smul] at h1
    have h2 : (((∑ i, w i * (I i : ℤ) : ℤ) : CC) - (k : CC)) * coeff I g = 0 := by
      rw [sub_mul, h1, sub_self]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd (by exact_mod_cast sub_eq_zero.mp h3) hI
    · exact h3
  · intro hg
    ext I
    rw [coeff_seriesEuler, coeff_smul]
    by_cases hI : ∑ i, w i * (I i : ℤ) = k
    · rw [hI]
    · rw [hg I hI, mul_zero, mul_zero]

end
end AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
