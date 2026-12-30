import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FormalGroupLawTaylor.SubstitutionLemmas

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.UltrametricPolydiscs
  MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem cc_inL {g : ℕ} (f : MvPowerSeries (Fin g) Cp) : constantCoeff (inL f) = constantCoeff f :=
  cc_subst _ (fun _ => constantCoeff_X _) f

theorem cc_inR {g : ℕ} (f : MvPowerSeries (Fin g) Cp) : constantCoeff (inR f) = constantCoeff f :=
  cc_subst _ (fun _ => constantCoeff_X _) f

theorem exp_pderiv {τ : Type} [DecidableEq τ] (S : W4Base p Cp G) {u : Fin S.g → MvPowerSeries τ Cp}
    (hu : HasSubst u) (lam : Fin S.g → Cp) (k : τ) :
    pderiv (R := Cp) k (subst u (S.expLin lam)) =
      (∑ i, C (lam i) * pderiv (R := Cp) k (u i)) * subst u (S.expLin lam) := by
  rw [AbsoluteGrothendieck.SenFunctionGaussPoints.U.SubstChainRule.pderiv_subst_eq_sum hu, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.w_pderiv_exp, subst_mul hu, subst_C]
  ring

theorem exp_cc (S : W4Base p Cp G) (lam : Fin S.g → Cp) : constantCoeff (S.expLin lam) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_coeff_expLin]
  simp

theorem subst_add_expLin_eq_inL_mul_inR (S : W4Base p Cp G) (lam : Fin S.g → Cp) :
    subst (fun i : Fin S.g => (X (Sum.inl i) + X (Sum.inr i) : MvPowerSeries (Fin S.g ⊕ Fin S.g) Cp))
      (S.expLin lam) = inL (S.expLin lam) * inR (S.expLin lam) := by
  classical
  have cA : ∀ i : Fin S.g, constantCoeff
      (X (Sum.inl i) + X (Sum.inr i) : MvPowerSeries (Fin S.g ⊕ Fin S.g) Cp) = 0 := by simp
  have hA := hasSubst_of_constantCoeff_zero cA
  have hL : HasSubst (fun i : Fin S.g => (X (Sum.inl i) : MvPowerSeries (Fin S.g ⊕ Fin S.g) Cp)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hR : HasSubst (fun i : Fin S.g => (X (Sum.inr i) : MvPowerSeries (Fin S.g ⊕ Fin S.g) Cp)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have one : ∀ {σ' τ' : Type} {u : σ' → MvPowerSeries τ' Cp}, HasSubst u →
      subst u (1 : MvPowerSeries σ' Cp) = 1 := fun hu => by rw [← substAlgHom_apply hu, map_one]
  have e1 : S.expLin lam * S.expLin (-lam) = 1 := by
    rw [← AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_expLin_add, add_neg_cancel, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_expLin_zero]
  have iL : inL (S.expLin lam) * inL (S.expLin (-lam)) = 1 := by
    unfold inL; rw [← subst_mul hL, e1, one hL]
  have iR : inR (S.expLin lam) * inR (S.expLin (-lam)) = 1 := by
    unfold inR; rw [← subst_mul hR, e1, one hR]
  have key : subst (fun i : Fin S.g => (X (Sum.inl i) + X (Sum.inr i) :
      MvPowerSeries (Fin S.g ⊕ Fin S.g) Cp)) (S.expLin lam) *
      (inL (S.expLin (-lam)) * inR (S.expLin (-lam))) = 1 := by
    refine pderiv.ext (fun k => ?_) ?_
    · rw [pderiv_one, Derivation.leibniz, Derivation.leibniz]
      unfold inL inR
      rw [exp_pderiv S hA, exp_pderiv S hL, exp_pderiv S hR]
      simp only [map_add, mul_add, Finset.sum_add_distrib, Pi.neg_apply, map_neg, neg_mul,
        Finset.sum_neg_distrib, smul_eq_mul]
      ring
    · unfold inL inR
      rw [map_mul, map_mul, cc_subst _ cA, cc_subst _ (fun _ => constantCoeff_X _),
        cc_subst _ (fun _ => constantCoeff_X _), exp_cc, exp_cc]
      simp
  calc _ = subst (fun i : Fin S.g => (X (Sum.inl i) + X (Sum.inr i) :
        MvPowerSeries (Fin S.g ⊕ Fin S.g) Cp)) (S.expLin lam) *
        ((inL (S.expLin lam) * inL (S.expLin (-lam))) *
        (inR (S.expLin lam) * inR (S.expLin (-lam)))) := by rw [iL, iR, mul_one, mul_one]
    _ = (subst (fun i : Fin S.g => (X (Sum.inl i) + X (Sum.inr i) :
        MvPowerSeries (Fin S.g ⊕ Fin S.g) Cp)) (S.expLin lam) *
        (inL (S.expLin (-lam)) * inR (S.expLin (-lam)))) *
        (inL (S.expLin lam) * inR (S.expLin lam)) := by ring
    _ = _ := by rw [key, one_mul]

end

end AbsoluteGrothendieck.TiltCurvesLeaf
