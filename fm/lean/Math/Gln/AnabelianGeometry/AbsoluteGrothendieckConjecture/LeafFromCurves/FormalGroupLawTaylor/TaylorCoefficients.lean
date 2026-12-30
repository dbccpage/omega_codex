import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FormalGroupLawTaylor.GroupLawIntegrality

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.UltrametricPolydiscs
  MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

section
variable {R σ τ : Type} [CommRing R] [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ]

theorem curry_subst_X_inl (f : MvPowerSeries σ R) :
    cur (subst (fun s : σ => (X (Sum.inl s) : MvPowerSeries (σ ⊕ τ) R)) f) = C f :=
  (curveGivesTower_holds₃ R σ τ).2.1 f
theorem curry_subst_X_inr (f : MvPowerSeries τ R) :
    cur (subst (fun t : τ => (X (Sum.inr t) : MvPowerSeries (σ ⊕ τ) R)) f) =
      MvPowerSeries.map (C : R →+* MvPowerSeries σ R) f :=
  (curveGivesTower_holds₃ R σ τ).2.2.1 f
theorem constantCoeff_curry_eq_subst (f : MvPowerSeries (σ ⊕ τ) R) : constantCoeff (cur f) =
    subst (Sum.elim (fun s : σ => (X s : MvPowerSeries σ R)) (fun _ : τ => 0)) f :=
  (curveGivesTower_holds₃ R σ τ).2.2.2.2.1 f
theorem constantCoeff_coeff_curry_eq_coeff_subst (f : MvPowerSeries (σ ⊕ τ) R) (I : τ →₀ ℕ) : constantCoeff (coeff I (cur f)) =
    coeff I (subst (Sum.elim (fun _ : σ => (0 : MvPowerSeries τ R)) (fun t : τ => X t)) f) :=
  (curveGivesTower_holds₃ R σ τ).2.2.2.2.2.1 f I
end

variable {S : W4Base p Cp G}

theorem intS_X {σ : Type} (s : σ) : HasIntegralCoeffs₃ (X s : MvPowerSeries σ Cp) := by
  classical
  intro I
  rw [coeff_X]
  split_ifs <;> simp

theorem intS_subst_X {σ τ : Type} [Fintype σ] (e : σ → τ) {f : MvPowerSeries σ Cp}
    (hf : HasIntegralCoeffs₃ f) : HasIntegralCoeffs₃ (subst (fun s : σ => (X (e s) : MvPowerSeries τ Cp)) f) :=
  AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries.subst_int (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _)
    (fun s => intS_X (e s)) hf

theorem subst_inL {g : ℕ} {τ : Type} (b : Fin g ⊕ Fin g → MvPowerSeries τ Cp)
    (hb : ∀ k, constantCoeff (b k) = 0) (f : MvPowerSeries (Fin g) Cp) :
    subst b (inL f) = subst (fun s => b (Sum.inl s)) f := by
  unfold inL; exact subst_subst_X Sum.inl b hb f

theorem subst_inR {g : ℕ} {τ : Type} (b : Fin g ⊕ Fin g → MvPowerSeries τ Cp)
    (hb : ∀ k, constantCoeff (b k) = 0) (f : MvPowerSeries (Fin g) Cp) :
    subst b (inR f) = subst (fun s => b (Sum.inr s)) f := by
  unfold inR; exact subst_subst_X Sum.inr b hb f

theorem inL_subst₂ {g : ℕ} (u : Fin g → MvPowerSeries (Fin g) Cp)
    (hu : ∀ k, constantCoeff (u k) = 0) (f : MvPowerSeries (Fin g) Cp) :
    inL (subst u f) = subst (fun s => inL (u s)) f := by
  unfold inL
  exact subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hu)
    (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _) f

theorem inR_subst₂ {g : ℕ} (u : Fin g → MvPowerSeries (Fin g) Cp)
    (hu : ∀ k, constantCoeff (u k) = 0) (f : MvPowerSeries (Fin g) Cp) :
    inR (subst u f) = subst (fun s => inR (u s)) f := by
  unfold inR
  exact subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hu)
    (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _) f

theorem subst_groupLaw_subst_curveLog_expLin (D : FormalLogarithmData S) (lam : Fin S.g → Cp) :
    subst D.FormalGroupLawOfLog (subst D.l (S.expLin lam)) =
      inL (subst D.l (S.expLin lam)) * inR (subst D.l (S.expLin lam)) := by
  have hB0 : ∀ k, constantCoeff
      (Sum.elim (fun i : Fin S.g => inL (D.l i)) (fun i => inR (D.l i)) k) = 0 := by
    intro k; cases k <;> simp [cc_inL, cc_inR, D.coord.1]
  have hB := hasSubst_of_constantCoeff_zero hB0
  have hV : HasSubst (fun i : Fin S.g =>
      (X (Sum.inl i) + X (Sum.inr i) : MvPowerSeries (Fin S.g ⊕ Fin S.g) Cp)) :=
    hasSubst_of_constantCoeff_zero fun i => by simp
  rw [subst_comp_subst_apply (curve_hasSubst_curveLog D) (hasSubst_groupLaw D)]
  simp only [subst_groupLaw_curveLog]
  have e1 : (fun j : Fin S.g => inL (D.l j) + inR (D.l j)) = fun s => subst
      (Sum.elim (fun i : Fin S.g => inL (D.l i)) (fun i => inR (D.l i)))
      (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (Fin S.g ⊕ Fin S.g) Cp) := by
    funext s; rw [subst_add hB, subst_X hB, subst_X hB]; rfl
  rw [e1, ← subst_comp_subst_apply hV hB, subst_add_expLin_eq_inL_mul_inR, subst_mul hB, subst_inL _ hB0,
    subst_inR _ hB0, inL_subst₂ _ D.coord.1, inR_subst₂ _ D.coord.1]
  rfl

theorem integralSeries_groupLaw (D : FormalLogarithmData S) (i : Fin S.g) : HasIntegralCoeffs₃ (D.FormalGroupLawOfLog i) := by
  refine D.cl (Fin S.g ⊕ Fin S.g) D.FormalGroupLawOfLog (constantCoeff_groupLaw D) (fun a ha => ?_) i
  rw [← subst_comp_subst_apply (curve_hasSubst_curveLog D) (hasSubst_groupLaw D), subst_groupLaw_subst_curveLog_expLin]
  exact (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries.integralSeriesSubring (K := Cp) (Fin S.g ⊕ Fin S.g)).mul_mem
    (intS_subst_X Sum.inl (D.int a ha)) (intS_subst_X Sum.inr (D.int a ha))

theorem taylorCoeff_mem_integralPowerSeries (D : FormalLogarithmData S) (I : Fin S.g →₀ ℕ) {f : S.PS} (hf : f ∈ S.integralPowerSeries) :
    D.TranslateCoefficient I f ∈ S.integralPowerSeries := by
  have h : HasIntegralCoeffs₃ (subst D.FormalGroupLawOfLog f) :=
    AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries.subst_int (hasSubst_groupLaw D) (fun k => integralSeries_groupLaw D k) hf
  intro J
  exact h (Finsupp.sumElim J I)

theorem curve_taylorCoeff_zero (D : FormalLogarithmData S) (f : S.PS) : D.TranslateCoefficient 0 f = f := by
  show coeff 0 (cur (subst D.FormalGroupLawOfLog f)) = f
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_curry_eq_subst, subst_comp_subst_apply (hasSubst_groupLaw D)
    (hasSubst_of_constantCoeff_zero fun k => by cases k <;> simp)]
  simp only [groupLaw_subst_X_zero]
  exact congrFun subst_self f

theorem constantCoeff_taylorCoeff (D : FormalLogarithmData S) (I : Fin S.g →₀ ℕ) (f : S.PS) :
    constantCoeff (D.TranslateCoefficient I f) = coeff I f := by
  show constantCoeff (coeff I (cur (subst D.FormalGroupLawOfLog f))) = coeff I f
  rw [constantCoeff_coeff_curry_eq_coeff_subst, subst_comp_subst_apply (hasSubst_groupLaw D)
    (hasSubst_of_constantCoeff_zero fun k => by cases k <;> simp)]
  simp only [groupLaw_subst_zero_X]
  rw [subst_self]; rfl

theorem taylorCoeff_C_mul (D : FormalLogarithmData S) (c : Cp) (f : S.PS) (I : Fin S.g →₀ ℕ) :
    D.TranslateCoefficient I (C c * f) = C c * D.TranslateCoefficient I f := by
  show coeff I (cur (subst D.FormalGroupLawOfLog (C c * f))) = C c * coeff I (cur (subst D.FormalGroupLawOfLog f))
  rw [subst_mul (hasSubst_groupLaw D), subst_C, currySeries_mul, currySeries_C, coeff_C_mul]

theorem taylorCoeff_unitSeries (D : FormalLogarithmData S) (a : padicRationalSpace p S.h) (I : Fin S.g →₀ ℕ) :
    D.TranslateCoefficient I (D.ua a) = C (coeff I (D.ua a)) * D.ua a := by
  show coeff I (cur (subst D.FormalGroupLawOfLog (subst D.l (S.expLin (S.lin a))))) = _
  rw [subst_groupLaw_subst_curveLog_expLin, currySeries_mul]
  unfold inL inR
  rw [curry_subst_X_inl, curry_subst_X_inr, coeff_C_mul, coeff_map, mul_comm]
  rfl

end

end AbsoluteGrothendieck.TiltCurvesLeaf
