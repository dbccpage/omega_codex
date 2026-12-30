import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.BaseChange.RingMap

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h h' : ℕ}

theorem ps_log (σ0 : padicAbsGaloisGroup p) (M : Fin h → Fin h' → ℤ_[p]) (i : Fin h) :
    ps_R σ0 M (logOneAddX₂ p i) = ∑ k, C ((rankOneBaseCp p).ι (M i k)) * logOneAddX₂ p k := by
  set φ := ps_phi (p := p) M with hφ
  have hq : HasSubst (fun _ : Fin 1 => φ i) :=
    hasSubst_of_constantCoeff_zero fun _ => ps_phi_const M i
  have h1 : ps_R σ0 M (logOneAddX₂ p i) = subst (fun _ : Fin 1 => φ i) (mulFormalLog (Cp := ℂ_[p])) := by
    rw [ps_R, RingHom.comp_apply, ps_map_log,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom, log_eq_renameToVariable_mulFormalLog, renameToVariable,
      rename_eq_subst, subst_comp_subst_apply _ (ps_hs M)]
    · congr 1
      funext s
      show subst _ (X i) = _
      rw [subst_X (ps_hs M)]
    · exact hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  rw [h1]
  have hinv : subst (fun _ : Fin 1 => φ i) (pderiv (R := ℂ_[p]) 0 (mulFormalLog (Cp := ℂ_[p]))) *
      (1 + φ i) = 1 := by
    have hh := mulInvariantDerivation_log (Cp := ℂ_[p])
    rw [mulInvariantDerivation_apply] at hh
    have h2 := congrArg (subst (fun _ : Fin 1 => φ i)) hh
    have h3 : subst (fun _ : Fin 1 => φ i) (1 : MvPowerSeries (Fin 1) ℂ_[p]) = 1 := by
      rw [← coe_substAlgHom hq, map_one]
    rw [subst_mul hq, subst_add hq, subst_X hq, h3] at h2
    rw [mul_comm]
    exact h2
  apply sub_eq_zero.mp
  refine AbsoluteGrothendieck.MultivariableSenOperator.Leaf.eq_of_constantCoeff_eq_of_invariant_deriv_eq (c := fun _ : Fin h' => (0 : ℂ_[p])) (H := 0) ?_ ?_ ?_
  · rw [map_sub, AbsoluteGrothendieck.MultivariableSenOperator.Leaf.constantCoeff_subst_of_constantCoeff_eq_zero hq (fun _ => ps_phi_const M i),
      mulFormalLog_const, map_sum, map_zero]
    simp [log_eq_renameToVariable_mulFormalLog, renameToVariable_const, mulFormalLog_const]
  · intro m
    rw [map_sub, mul_sub, map_sum, Finset.mul_sum]
    rw [AbsoluteGrothendieck.MultivariableSenOperator.Leaf.restriction_chain hq (fun _ => ps_phi_const M i), Fin.sum_univ_one]
    have hB : ∀ k, (1 + X m) * pderiv (R := ℂ_[p]) m
        (C ((rankOneBaseCp p).ι (M i k)) * logOneAddX₂ p k) =
        C ((rankOneBaseCp p).ι (M i k)) * (if m = k then 1 else 0) := by
      intro k
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_C, mul_zero, add_zero,
        mul_left_comm]
      split_ifs with hmk
      · subst hmk; rw [one_add_X_mul_pderiv_log_self]
      · rw [pderiv_log_one_add_X_of_ne k m hmk, mul_zero]
    simp_rw [hB, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    rw [show (1 + X m) * (subst (fun _ : Fin 1 => φ i) (pderiv (R := ℂ_[p]) 0 (mulFormalLog (Cp := ℂ_[p]))) *
        pderiv (R := ℂ_[p]) m (φ i)) =
        subst (fun _ : Fin 1 => φ i) (pderiv (R := ℂ_[p]) 0 (mulFormalLog (Cp := ℂ_[p]))) *
          ((1 + X m) * pderiv (R := ℂ_[p]) m (φ i)) by ring, hφ, ps_th_phi, ← hφ]
    rw [show subst (fun _ : Fin 1 => φ i) (pderiv (R := ℂ_[p]) 0 (mulFormalLog (Cp := ℂ_[p]))) *
        (C ((rankOneBaseCp p).ι (M i m)) * (1 + φ i)) =
        C ((rankOneBaseCp p).ι (M i m)) *
          (subst (fun _ : Fin 1 => φ i) (pderiv (R := ℂ_[p]) 0 (mulFormalLog (Cp := ℂ_[p]))) * (1 + φ i))
        by ring, hinv]
    simp
  · intro m
    simp

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
