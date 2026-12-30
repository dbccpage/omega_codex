import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.CrossedHomomorphisms.TraceBoundStatements

namespace AbsoluteGrothendieck.SecondMomentModules.Mod
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem ap_trR : groupRingLinearTraceBound p := by
  intro h n r e ψ hψ
  classical
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  choose w hw using hψ
  let b := Pi.basis (fun _ : Fin r => AddMonoidAlgebra.basis (levelQuotientGroup₂ p h n) ℤ_[p])
  have key : ∀ x : (Σ _ : Fin r, levelQuotientGroup₂ p h n),
      b.repr ((ψ.restrictScalars ℤ_[p]) (b x)) x = (p : ℤ_[p]) ^ e * ((w x.1) x.1).coeff 0 := by
    rintro ⟨i, q⟩
    have hb : b ⟨i, q⟩ = groupRingOf p q • (Pi.single i 1 : Fin r → levelGroupRing p h n) := by
      rw [Pi.basis_apply, AddMonoidAlgebra.basis_apply]
      funext j
      by_cases hj : j = i
      · subst hj
        simp [groupRingOf]
      · simp [hj, groupRingOf]
    rw [LinearMap.restrictScalars_apply, hb, map_smul, hw i, Pi.basis_repr]
    show ((groupRingOf p q • ((p : ℤ_[p]) ^ e • w i)) i).coeff q = _
    simp only [Pi.smul_apply, smul_eq_mul, groupRingOf, AddMonoidAlgebra.coeff_single_mul_apply,
      neg_add_cancel, one_mul]
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [LinearMap.trace_eq_matrix_trace ℤ_[p] b, Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, key]
  have hcard : (Fintype.card (levelQuotientGroup₂ p h n) : ℤ_[p]) = (p : ℤ_[p]) ^ (n * h) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]
    push_cast
    rfl
  have hsum : ∑ x : (Σ _ : Fin r, levelQuotientGroup₂ p h n), (p : ℤ_[p]) ^ e * ((w x.1) x.1).coeff 0 =
      (p : ℤ_[p]) ^ (n * h + e) * ∑ i, ((w i) i).coeff 0 := by
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsum, norm_mul, PadicInt.norm_p_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

end
end AbsoluteGrothendieck.SecondMomentModules.Mod
