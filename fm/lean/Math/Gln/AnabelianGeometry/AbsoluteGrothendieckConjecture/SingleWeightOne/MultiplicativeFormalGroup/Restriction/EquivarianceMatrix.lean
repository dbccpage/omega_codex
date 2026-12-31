import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.EquivarianceLogarithm

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

theorem multLeafBasisVec_mem_lat_zero (i : Fin S.g) : multLeafBasisVec S hgh i ∈ S.lat 0 := by
  intro m
  simp only [multLeafBasisVec, pow_zero]
  by_cases h : m = Fin.cast hgh i
  · subst h; simp
  · simp [h]

theorem act_mem_lat_zero (σ : G) (a : padicRationalSpace p S.h) (ha : a ∈ S.lat 0) : S.act σ a ∈ S.lat 0 := by
  intro m
  have h1 : ∀ i, ‖a i‖ ≤ 1 := fun i => by simpa using ha i
  simpa using S.act_lat σ a h1 m

theorem act_log (σ : G) (i : Fin S.g) :
    multLeafAct S hgh σ (logOnePlusVar S i) =
      ∑ k, C (S.ι (multLeafIntCoord S hgh (S.act σ (multLeafBasisVec S hgh i)) k)) * logOnePlusVar S k := by
  set U := multLeafGroupElement S hgh (S.act σ (multLeafBasisVec S hgh i)) with hU
  have hq : HasSubst (fun _ : Fin 1 => multLeafActVar S hgh σ i) :=
    hasSubst_of_constantCoeff_zero fun _ => actX_const S hgh σ i
  have h1 : multLeafAct S hgh σ (logOnePlusVar S i) =
      subst (fun _ : Fin 1 => multLeafActVar S hgh σ i) (mulFormalLog (Cp := Cp)) := by
    rw [multLeafAct, mapS_log, logOnePlusVar,
      subst_comp_subst_apply (hasSubst_Xi S i) (hasSubst_actX S hgh σ)]
    simp only [subst_X (hasSubst_actX S hgh σ)]
  rw [h1]
  have hinv : subst (fun _ : Fin 1 => multLeafActVar S hgh σ i) (pderiv (R := Cp) 0 (mulFormalLog (Cp := Cp))) * U = 1 := by
    have h := mulInvariantDerivation_log (Cp := Cp)
    rw [mulInvariantDerivation_apply] at h
    have h2 := congrArg (subst (fun _ : Fin 1 => multLeafActVar S hgh σ i)) h
    have h3 : subst (fun _ : Fin 1 => multLeafActVar S hgh σ i) (1 : MvPowerSeries (Fin 1) Cp) = 1 := by
      rw [← coe_substAlgHom hq, map_one]
    rw [subst_mul hq, subst_add hq, subst_X hq, h3] at h2
    have hUa : 1 + multLeafActVar S hgh σ i = U := by rw [multLeafActVar, hU]; ring
    rw [hUa] at h2
    rw [mul_comm]
    exact h2
  apply sub_eq_zero.mp
  have hode := eq_of_constantCoeff_eq_of_invariant_deriv_eq (c := fun _ : Fin S.g => (0 : Cp))
    (F := subst (fun _ : Fin 1 => multLeafActVar S hgh σ i) (mulFormalLog (Cp := Cp)) -
      ∑ k, C (S.ι (multLeafIntCoord S hgh (S.act σ (multLeafBasisVec S hgh i)) k)) * logOnePlusVar S k)
    (H := 0) ?_ ?_ ?_
  · exact hode
  · rw [map_sub, constantCoeff_subst_of_constantCoeff_eq_zero hq (fun _ => actX_const S hgh σ i), mulFormalLog_const,
      map_sum]
    simp [constantCoeff_logOnePlusVar]
  · intro m
    rw [map_sub, mul_sub, map_sum, Finset.mul_sum]
    rw [restriction_chain hq (fun _ => actX_const S hgh σ i), Fin.sum_univ_one]
    have hB : ∀ k, (1 + X m) * pderiv (R := Cp) m
        (C (S.ι (multLeafIntCoord S hgh (S.act σ (multLeafBasisVec S hgh i)) k)) * logOnePlusVar S k) =
        C (S.ι (multLeafIntCoord S hgh (S.act σ (multLeafBasisVec S hgh i)) k)) * (if m = k then 1 else 0) := by
      intro k
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_C, mul_zero, add_zero,
        mul_left_comm, th_log]
    simp_rw [hB, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    have hC : (1 + X m) * (subst (fun _ : Fin 1 => multLeafActVar S hgh σ i)
        (pderiv (R := Cp) 0 (mulFormalLog (Cp := Cp))) * pderiv (R := Cp) m (multLeafActVar S hgh σ i)) =
        subst (fun _ : Fin 1 => multLeafActVar S hgh σ i) (pderiv (R := Cp) 0 (mulFormalLog (Cp := Cp))) *
          ((1 + X m) * pderiv (R := Cp) m U) := by
      rw [multLeafActVar, map_sub, pderiv_one, sub_zero, ← hU]
      ring
    rw [hC, one_add_X_mul_pderiv_multLeafGroupElement, ← hU]
    rw [show subst (fun _ : Fin 1 => multLeafActVar S hgh σ i) (pderiv (R := Cp) 0 (mulFormalLog (Cp := Cp))) *
        (C (S.ι (multLeafIntCoord S hgh (S.act σ (multLeafBasisVec S hgh i)) m)) * U) =
        C (S.ι (multLeafIntCoord S hgh (S.act σ (multLeafBasisVec S hgh i)) m)) *
          (subst (fun _ : Fin 1 => multLeafActVar S hgh σ i) (pderiv (R := Cp) 0 (mulFormalLog (Cp := Cp))) * U)
        by ring, hinv]
    simp
  · intro m
    simp

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
