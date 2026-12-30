import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.TaylorCoefficients.Substitution

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.UltrametricPolydiscs
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} {D : FormalLogarithmData S}

theorem subst_scaledLog_groupLaw_compat (hDe : D.PDe) {Z : Fin S.g → S.PS}
    {F : Fin S.g → MvPowerSeries (Fin S.g ⊕ Fin S.g) Cp} (hZ : ∀ i : Fin S.g, constantCoeff (Z i) = 0)
    (hL : Law Z F) (c : Cp)
    (i : Fin S.g) :
    subst (both fun i : Fin S.g => subst (fun j : Fin S.g => (C c * D.l j : S.PS)) (Z i)) (F i) =
      subst D.FormalGroupLawOfLog (subst (fun j : Fin S.g => (C c * D.l j : S.PS)) (Z i)) := by
  set σ : Fin S.g → S.PS := fun j => C c * D.l j with hσ
  have h0 : ∀ j, constantCoeff (σ j) = 0 := fun j => by simp [hσ, D.coord.1 j]
  have hs : HasSubst σ := hasSubst_of_constantCoeff_zero h0
  have hb : HasSubst (both σ) := hasSubst_of_constantCoeff_zero (constantCoeff_both_eq_zero h0)
  have hFl : HasSubst D.FormalGroupLawOfLog := hasSubst_of_constantCoeff_zero fun i => (hDe.1 i).2
  have hA : HasSubst (fun i : Fin S.g => (X (Sum.inl i) + X (Sum.inr i) :
      MvPowerSeries (Fin S.g ⊕ Fin S.g) Cp)) := hasSubst_of_constantCoeff_zero fun _ => by simp
  have e := congrArg (subst (both σ)) (hL i)
  rw [addV, subst_comp_subst_apply hA hb,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_both_eq_zero hZ)) hb] at e
  have e1 : (fun x => subst (both σ) (both Z x)) = both fun i : Fin S.g => subst σ (Z i) := by
    funext x
    rcases x with s | t
    · show subst _ (subst _ (Z s)) = subst _ (subst _ (Z s))
      rw [subst_comp_subst_apply hasSubst_X_inl hb, subst_comp_subst_apply hs hasSubst_X_inl]
      simp only [subst_X hb]
      rfl
    · show subst _ (subst _ (Z t)) = subst _ (subst _ (Z t))
      rw [subst_comp_subst_apply hasSubst_X_inr hb, subst_comp_subst_apply hs hasSubst_X_inr]
      simp only [subst_X hb]
      rfl
  rw [← e1, ← e, subst_comp_subst_apply hs hFl]
  congr 1
  funext j
  rw [subst_add hb, subst_X hb, subst_X hb, hσ]
  show inL (C c * D.l j) + inR (C c * D.l j) = subst D.FormalGroupLawOfLog (C c * D.l j)
  rw [subst_mul hFl, hDe.2.1 j, inL, inR, subst_mul hasSubst_X_inl, subst_mul hasSubst_X_inr, subst_C, subst_C, subst_C,
    mul_add]
  rfl

theorem taylorCoeffProperties_of_curveGivesTower (hS : SubAuxiliaryStatement) (hC : CurveStatement) (hd : DiscAll S) (hDe : D.PDe) : D.Ptb := by
  intro n r hT hr0 hr1 hK x hx I
  obtain ⟨-, -, Z, F, hZ, hL, hF, him, hon, hnm, -⟩ := hd n hT
  have hZs : HasSubst Z := hasSubst_of_constantCoeff_zero hZ.1
  set σ : Fin S.g → S.PS := fun j => C ((p : Cp) ^ n) * D.l j with hσ
  have h0 : ∀ j, constantCoeff (σ j) = 0 := fun j => by simp [hσ, D.coord.1 j]
  have hs : HasSubst σ := hasSubst_of_constantCoeff_zero h0
  set u : Fin S.g → S.PS := fun i => subst σ (Z i) with hu
  have hu0 : ∀ i, constantCoeff (u i) = 0 := fun i => constantCoeff_subst_eq_zero hs h0 (hZ.1 i)
  have hub : ∀ i, IsRestricted (fun _ : Fin S.g => r) (u i) ∧
      gaussNorm (fun a : Cp => ‖a‖) (fun _ : Fin S.g => r) (u i) ≤ 1 := by
    intro i
    obtain ⟨y, hy, e⟩ := hon (X i) (isRestricted_X_variable _ _)
    have e2 : D.k n y = u i := by rw [FormalLogarithmData.k, e, subst_X hZs]
    have := hK y hy
    rw [e2, hnm y hy (X i) (isRestricted_X_variable _ _) e] at this
    exact ⟨this.1, this.2.trans (gaussNorm_X_le_radius _ (fun _ => one_pos) i)⟩
  obtain ⟨f, hf, ef⟩ := him x hx
  obtain ⟨h1, h2⟩ := gaussNorm_coeff_curry_rightSubstFamily_le hS hr0 hF hu0 (fun i => (hub i).1) (fun i => (hub i).2) hf I
  obtain ⟨y, hy, ey⟩ := hon _ h1
  refine ⟨y, hy, ?_, ?_⟩
  · have hFs : HasSubst F := hasSubst_of_constantCoeff_zero fun i => (hF i).2.2.1
    have hFl : HasSubst D.FormalGroupLawOfLog := hasSubst_of_constantCoeff_zero fun i => (hDe.1 i).2
    rw [FormalLogarithmData.k, FormalLogarithmData.k, ey, ef, subst_comp_subst_apply hZs hs, subst_comp_subst_apply hZs hs]
    refine (subst_coeff_curry_rightSubstFamily hC hu0 _ I).trans ?_
    rw [FormalLogarithmData.TranslateCoefficient, subst_comp_subst_apply hFs (hasSubst_of_constantCoeff_zero (constantCoeff_both_eq_zero hu0)),
      subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hu0) hFl]
    congr 3
    funext i
    exact subst_scaledLog_groupLaw_compat hDe hZ.1 hL _ i
  · rw [hnm y hy _ h1 ey, hnm x hx f hf ef]
    exact h2

theorem curveTaylorBoundProperty_holds (p : ℕ) [Fact p.Prime] : CurveTaylorBoundProperty p :=
  fun hS hC _ _ _ _ hd _ _ hDe => taylorCoeffProperties_of_curveGivesTower hS hC hd hDe

end

end AbsoluteGrothendieck.TiltCurvesLeaf
