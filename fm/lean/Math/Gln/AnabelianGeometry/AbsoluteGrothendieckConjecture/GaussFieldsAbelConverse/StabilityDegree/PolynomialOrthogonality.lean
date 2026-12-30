import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityStatements

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.CyclicTowerValuations AbsoluteGrothendieck.GaussFieldAbelConverse

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem norm_ev_eq_gaussNorm (S : gaussFieldSetting p CC) (P : MvPolynomial (Fin S.g) S.C') :
    ‖ev S P‖ = mvPolynomialGaussNorm P := S.gauss P

theorem exists_norm_const_eq_norm_ev (S : gaussFieldSetting p CC) (P : MvPolynomial (Fin S.g) S.C') :
    ∃ c : S.C', ‖(c : CC)‖ = ‖ev S P‖ := by
  rw [norm_ev_eq_gaussNorm]
  by_cases hP : P = 0
  · subst hP; exact ⟨0, by simp [mvPolynomialGaussNorm]⟩
  · obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup P.support
      (MvPolynomial.support_nonempty.mpr hP) (fun m => ‖((P.coeff m : S.C') : CC)‖₊)
    refine ⟨P.coeff m, ?_⟩
    unfold mvPolynomialGaussNorm; rw [hm]; rfl

theorem ev_C_mul (S : gaussFieldSetting p CC) (c : S.C') (P : MvPolynomial (Fin S.g) S.C') :
    ev S (MvPolynomial.C c * P) = (c : CC) * ev S P := by
  simp [ev]

theorem norm_ev_le_norm_sum_of_resInd (S : gaussFieldSetting p CC) {n : ℕ} (b : Fin n → CC) (hb : ResInd S b)
    (P : Fin n → MvPolynomial (Fin S.g) S.C') (j : Fin n) :
    ‖ev S (P j)‖ ≤ ‖∑ i, ev S (P i) * b i‖ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => ‖ev S (P i)‖)
    ⟨j, Finset.mem_univ _⟩
  obtain ⟨c, hc⟩ := exists_norm_const_eq_norm_ev S (P i0)
  have hjpos : 0 < ‖ev S (P j)‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  have hM : ‖ev S (P j)‖ ≤ ‖(c : CC)‖ := hc ▸ hi0 j (Finset.mem_univ _)
  have hcpos : 0 < ‖(c : CC)‖ := lt_of_lt_of_le hjpos hM
  have hc0 : (c : CC) ≠ 0 := norm_pos_iff.mp hcpos
  have hcoe : ((c⁻¹ : S.C') : CC) = (c : CC)⁻¹ := by simp
  have hQ : ∀ i, ‖ev S (MvPolynomial.C c⁻¹ * P i)‖ = ‖(c : CC)‖⁻¹ * ‖ev S (P i)‖ := by
    intro i; rw [ev_C_mul, hcoe, norm_mul, norm_inv]
  have hQle : ∀ i, ‖ev S (MvPolynomial.C c⁻¹ * P i)‖ ≤ 1 := by
    intro i; rw [hQ, inv_mul_le_iff₀ hcpos, mul_one, hc]; exact hi0 i (Finset.mem_univ _)
  have hsum : ‖∑ i, ev S (MvPolynomial.C c⁻¹ * P i) * b i‖ < 1 := by
    have : ∑ i, ev S (MvPolynomial.C c⁻¹ * P i) * b i = (c : CC)⁻¹ * ∑ i, ev S (P i) * b i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [ev_C_mul, hcoe, mul_assoc]
    rw [this, norm_mul, norm_inv, inv_mul_lt_iff₀ hcpos, mul_one]
    exact lt_of_lt_of_le hlt hM
  have h1 := hb.2 _ hQle hsum i0
  rw [hQ, ← hc, inv_mul_cancel₀ hcpos.ne'] at h1
  exact lt_irrefl _ h1

end AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

end
