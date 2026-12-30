import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateNorm.Substitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.FormalCoordinates.ChainRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.PartialDerivatives

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ} {l : Fin (m + 1) → PowerSeries CC}

theorem powerSeries_hasSubst_X (i : Fin (m + 1)) : PowerSeries.HasSubst (X i : PS m CC) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (by simp)

theorem inVariable_mul₂ (i : Fin (m + 1)) (f g : PowerSeries CC) : (inV i (f * g) : PS m CC) = inV i f * inV i g :=
  PowerSeries.subst_mul (powerSeries_hasSubst_X i) f g
theorem inVariable_add (i : Fin (m + 1)) (f g : PowerSeries CC) : (inV i (f + g) : PS m CC) = inV i f + inV i g :=
  PowerSeries.subst_add (powerSeries_hasSubst_X i) f g
theorem inVariable_C (i : Fin (m + 1)) (c : CC) : (inV i (PowerSeries.C c) : PS m CC) = C c := by
  classical
  ext I
  rw [coeff_inVariable₂, coeff_C, PowerSeries.coeff_C]
  by_cases h : I = 0
  · simp [h]
  · rw [if_neg h]
    split_ifs with h1 h2
    · exact absurd (by rw [h1, h2, Finsupp.single_zero]) h
    · rfl
    · rfl

theorem coordSubst_comp {u : Fin (m + 1) → PowerSeries CC} (h0 : ∀ i, PowerSeries.constantCoeff (l i) = 0)
    (hu : ∀ i, PowerSeries.constantCoeff (u i) = 0) (f : PS m CC) :
    sb u (sb l f) = sb (fun i => PowerSeries.subst (u i) (l i)) f := by
  rw [coordSubst_eq_subst, coordSubst_eq_subst, coordSubst_eq_subst, subst_comp_subst_apply (nu_hasSubst h0) (nu_hasSubst hu)]
  congr 1
  funext i
  exact coordSubst_inVariable hu i (l i)

variable [CharZero CC]

theorem nu_ex_single (i : Fin (m + 1)) (y : CC) : (ex (Pi.single i y) : PS m CC) = inV i (es y) := by
  classical
  ext I
  rw [coeff_inVariable₂, coeff_expSeries]
  split_ifs with h
  · rw [Finset.prod_eq_single i]
    · simp [es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv]
    · intro j _ hj
      have : I j = 0 := by rw [h, Finsupp.single_eq_of_ne hj]
      simp [this]
    · simp
  · obtain ⟨j, hj, h0⟩ : ∃ j, j ≠ i ∧ I j ≠ 0 := by
      by_contra hc
      apply h
      ext j
      by_cases e : j = i
      · rw [e, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne e]
        by_contra h1
        exact hc ⟨j, e, h1⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Pi.single_eq_of_ne hj, h0])

theorem nu_ex_prod (y : Fin (m + 1) → CC) : (ex y : PS m CC) = ∏ i, inV i (es (y i)) := by
  conv_lhs => rw [← Finset.univ_sum_single y, expSeries_sum]
  exact Finset.prod_congr rfl fun i _ => nu_ex_single i (y i)

theorem coordSubst_exp_eq_prod (h0 : ∀ i, PowerSeries.constantCoeff (l i) = 0) (y : Fin (m + 1) → CC) :
    sb l (ex y) = ∏ i, inV i (e1 (l i) (y i)) := by
  rw [nu_ex_prod, ← coordSubstHom_apply h0, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [coordSubstHom_apply, coordSubst_inVariable h0]; rfl

theorem pderiv_inVariable (i j : Fin (m + 1)) (g : PowerSeries CC) :
    pderiv (R := CC) j (inV i g : PS m CC) = if i = j then inV i (PowerSeries.derivative (R := CC) g) else 0 := by
  rw [inV, PointsSpecialisationsForms.FormalCoordinates₂.pderiv_powerSeries_subst_chain_rule j g (by simp)]
  split_ifs with h
  · subst h
    rw [pderiv_X_self, mul_one]
    rfl
  · rw [pderiv_X_of_ne h, mul_zero]

theorem pderiv_coordSubst (h0 : ∀ i, PowerSeries.constantCoeff (l i) = 0) (j : Fin (m + 1)) (f : PS m CC) :
    pderiv (R := CC) j (sb l f) = sb l (pderiv (R := CC) j f) * inV j (PowerSeries.derivative (R := CC) (l j)) := by
  rw [coordSubst_eq_subst, PointsSpecialisationsForms.FormalCoordinates₂.pderiv_subst_chain_rule₃ (nu_Z_cc h0), Finset.sum_eq_single j]
  · rw [nuZ, pderiv_inVariable, if_pos rfl]
    rfl
  · intro i _ hi
    rw [nuZ, pderiv_inVariable, if_neg hi, mul_zero]
  · simp

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm
