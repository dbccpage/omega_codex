import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.LeafStatements

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.UltrametricPolydiscs MvPowerSeries Filter Topology

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {g : ℕ}

theorem gaussNorm_X_le_radius {σ : Type} (ρ : σ → ℝ) (hρ : ∀ s, 0 < ρ s) (s : σ) :
    gaussNorm (fun a : K => ‖a‖) ρ (X s : MvPowerSeries σ K) ≤ ρ s := by
  classical
  refine ciSup_le fun t => ?_
  rw [coeff_X]
  split_ifs with h
  · subst h; simp
  · simpa using (hρ s).le

theorem isRestricted_X_variable {σ : Type} (ρ : σ → ℝ) (s : σ) : IsRestricted ρ (X s : MvPowerSeries σ K) :=
  isRestricted_monomial ρ _ _

theorem unitGaussNorm_le_one_of_integralSeries {σ : Type} {f : MvPowerSeries σ K} (h : HasIntegralCoeffs₃ f) : gn f ≤ 1 := by
  refine ciSup_le fun t => ?_
  simpa [Finsupp.prod] using h t

theorem hasSubst_X_inl : HasSubst (fun i : Fin g => (X (Sum.inl i) : MvPowerSeries (Fin g ⊕ Fin g) K)) :=
  hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _

theorem hasSubst_X_inr : HasSubst (fun i : Fin g => (X (Sum.inr i) : MvPowerSeries (Fin g ⊕ Fin g) K)) :=
  hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _

theorem constantCoeff_inL_eq_zero {f : MvPowerSeries (Fin g) K} (h : constantCoeff f = 0) : constantCoeff (inL f) = 0 :=
  constantCoeff_subst_eq_zero hasSubst_X_inl (fun _ => constantCoeff_X _) h

theorem constantCoeff_inR_eq_zero {f : MvPowerSeries (Fin g) K} (h : constantCoeff f = 0) : constantCoeff (inR f) = 0 :=
  constantCoeff_subst_eq_zero hasSubst_X_inr (fun _ => constantCoeff_X _) h

theorem constantCoeff_both_eq_zero {u : Fin g → MvPowerSeries (Fin g) K} (h : ∀ i, constantCoeff (u i) = 0)
    (x : Fin g ⊕ Fin g) : constantCoeff (both u x) = 0 := by
  cases x with
  | inl s => exact constantCoeff_inL_eq_zero (h s)
  | inr t => exact constantCoeff_inR_eq_zero (h t)

def rightSubstFamily (u : Fin g → MvPowerSeries (Fin g) K) : Fin g ⊕ Fin g → MvPowerSeries (Fin g ⊕ Fin g) K :=
  Sum.elim (fun s : Fin g => X (Sum.inl s)) (fun t : Fin g => inR (u t))

theorem constantCoeff_rightSubstFamily {u : Fin g → MvPowerSeries (Fin g) K} (h : ∀ i, constantCoeff (u i) = 0)
    (x : Fin g ⊕ Fin g) : constantCoeff (rightSubstFamily u x) = 0 := by
  cases x with
  | inl s => exact constantCoeff_X _
  | inr t => exact constantCoeff_inR_eq_zero (h t)

theorem unitGaussNorm_coeff_currySeries_le {r : ℝ} (hr : 0 < r) {H : MvPowerSeries (Fin g ⊕ Fin g) K}
    (hH : IsRestricted (Sum.elim (fun _ : Fin g => (1 : ℝ)) (fun _ : Fin g => r)) H)
    (I : Fin g →₀ ℕ) : IsInUnitTateAlgebra (coeff I (cur H)) ∧ gn (coeff I (cur H)) ≤ r⁻¹ ^ multiIndexTotalDegree I *
      gaussNorm (fun a : K => ‖a‖) (Sum.elim (fun _ : Fin g => (1 : ℝ)) (fun _ : Fin g => r)) H := by
  have e : ∀ J : Fin g →₀ ℕ, ‖coeff J (coeff I (cur H))‖ * J.prod ((fun _ : Fin g => (1 : ℝ)) · ^ ·) =
      r⁻¹ ^ multiIndexTotalDegree I * (‖coeff (Finsupp.sumElim J I) H‖ * (Finsupp.sumElim J I).prod
        ((Sum.elim (fun _ : Fin g => (1 : ℝ)) (fun _ : Fin g => r)) · ^ ·)) := by
    intro J
    have h1 : (Finsupp.sumElim J I).prod
        ((Sum.elim (fun _ : Fin g => (1 : ℝ)) (fun _ : Fin g => r)) · ^ ·) = r ^ multiIndexTotalDegree I := by
      rw [Finsupp.prod_sumElim]
      simp [Finsupp.prod, multiIndexTotalDegree, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
    have h2 : coeff J (coeff I (cur H)) = coeff (Finsupp.sumElim J I) H := rfl
    rw [h1, h2, mul_left_comm, ← mul_pow, inv_mul_cancel₀ hr.ne']
    simp [Finsupp.prod]
  constructor
  · have hinj : Function.Injective fun J : Fin g →₀ ℕ => Finsupp.sumElim J I := by
      intro J J' h
      ext s
      exact DFunLike.congr_fun h (Sum.inl s)
    have := (hH.comp hinj.tendsto_cofinite).const_mul (r⁻¹ ^ multiIndexTotalDegree I)
    rw [mul_zero] at this
    exact this.congr fun J => (e J).symm
  · refine ciSup_le fun J => ?_
    refine (e J).trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact le_gaussNorm (fun a : K => ‖a‖) _ H hH.bddAbove_range_of_cofinite _

theorem gaussNorm_coeff_curry_rightSubstFamily_le (hS : SubAuxiliaryStatement) {r : ℝ} (hr : 0 < r) {F : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K}
    (hF : Tri F) {u : Fin g → MvPowerSeries (Fin g) K} (h0 : ∀ i, constantCoeff (u i) = 0)
    (hu : ∀ i, IsRestricted (fun _ : Fin g => r) (u i))
    (hu1 : ∀ i, gaussNorm (fun a : K => ‖a‖) (fun _ : Fin g => r) (u i) ≤ 1)
    {f : MvPowerSeries (Fin g) K} (hf : IsInUnitTateAlgebra f) (I : Fin g →₀ ℕ) :
    IsInUnitTateAlgebra (coeff I (cur (subst (rightSubstFamily u) (subst F f)))) ∧
      gn (coeff I (cur (subst (rightSubstFamily u) (subst F f)))) ≤ r⁻¹ ^ multiIndexTotalDegree I * gn f := by
  have hρ : ∀ x : Fin g ⊕ Fin g, 0 < Sum.elim (fun _ : Fin g => (1 : ℝ)) (fun _ : Fin g => r) x := by
    rintro (s | t)
    · exact one_pos
    · exact hr
  obtain ⟨h1, h2⟩ := hS K (Fin g) (Fin g ⊕ Fin g) (fun _ => 1) (fun _ => 1) F f (fun _ => one_pos)
    (fun _ => one_pos) (fun i => (hF i).2.2.1) (fun i => (hF i).1) (fun i => unitGaussNorm_le_one_of_integralSeries (hF i).2.1) hf
  have hR := fun t : Fin g => hS K (Fin g) (Fin g ⊕ Fin g) (fun _ => r) _
    (fun t : Fin g => X (Sum.inr t)) (u t) (fun _ => hr) hρ (fun _ => constantCoeff_X _)
    (fun _ => isRestricted_X_variable _ _) (fun t => gaussNorm_X_le_radius _ hρ (Sum.inr t)) (hu t)
  obtain ⟨h3, h4⟩ := hS K (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) (fun _ => 1) _ (rightSubstFamily u) (subst F f)
    (fun _ => one_pos) hρ (constantCoeff_rightSubstFamily h0)
    (by rintro (s | t); exacts [isRestricted_X_variable _ _, (hR t).1])
    (by rintro (s | t); exacts [gaussNorm_X_le_radius _ hρ (Sum.inl s), (hR t).2.trans (hu1 t)]) h1
  obtain ⟨h5, h6⟩ := unitGaussNorm_coeff_currySeries_le hr h3 I
  exact ⟨h5, h6.trans (mul_le_mul_of_nonneg_left (h4.trans h2) (by positivity))⟩

theorem subst_coeff_curry_rightSubstFamily (hC : CurveStatement) {u : Fin g → MvPowerSeries (Fin g) K}
    (h0 : ∀ i, constantCoeff (u i) = 0) (H : MvPowerSeries (Fin g ⊕ Fin g) K) (I : Fin g →₀ ℕ) :
    subst u (coeff I (cur (subst (rightSubstFamily u) H))) = coeff I (cur (subst (both u) H)) := by
  have h4 := (hC K (Fin g) (Fin g)).2.2.2.1 u X h0 (fun _ => constantCoeff_X _) (subst (rightSubstFamily u) H)
  simp only [map_X, subst_X hasSubst_X_inr] at h4
  rw [subst_self] at h4
  have hb : HasSubst (Sum.elim (fun s : Fin g => inL (u s))
      (fun t : Fin g => (X (Sum.inr t) : MvPowerSeries (Fin g ⊕ Fin g) K))) :=
    hasSubst_of_constantCoeff_zero (by rintro (s | t); exacts [constantCoeff_inL_eq_zero (h0 s), constantCoeff_X _])
  have e : (fun x => subst (Sum.elim (fun s : Fin g => inL (u s))
      (fun t : Fin g => (X (Sum.inr t) : MvPowerSeries (Fin g ⊕ Fin g) K))) (rightSubstFamily u x)) = both u := by
    funext x
    rcases x with s | t
    · exact subst_X hb _
    · show subst _ (subst _ (u t)) = subst _ (u t)
      rw [subst_comp_subst_apply hasSubst_X_inr hb]
      simp only [subst_X hb, Sum.elim_inr]
  rw [← e, ← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_rightSubstFamily h0)) hb]
  exact (congrArg (coeff I) h4).symm

end

end AbsoluteGrothendieck.TiltCurvesLeaf
