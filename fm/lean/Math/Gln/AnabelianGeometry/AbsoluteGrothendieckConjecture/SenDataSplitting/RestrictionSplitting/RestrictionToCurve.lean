import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.RestrictionSplitting.Rescaling
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.TaylorExpansion.RingHom

namespace AbsoluteGrothendieck.W71.Ti
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA
noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulSemiringAction G Cp]
    (S : W4Base p Cp G)

def firstAxisSubstitution : Fin S.g → PowerSeries Cp := fun i => if i = 0 then PowerSeries.X else 0

theorem constantCoeff_firstAxisSubstitution (i : Fin S.g) : PowerSeries.constantCoeff (firstAxisSubstitution S i) = 0 := by
  unfold firstAxisSubstitution; split_ifs <;> simp

theorem pt_has : MvPowerSeries.HasSubst (firstAxisSubstitution S) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (constantCoeff_firstAxisSubstitution S)

def firstAxisRestriction : S.PS →+* PowerSeries Cp := (MvPowerSeries.substAlgHom (pt_has S)).toRingHom

theorem firstAxisRestriction_apply (f : S.PS) : firstAxisRestriction S f = MvPowerSeries.subst (firstAxisSubstitution S) f := by
  simp [firstAxisRestriction, MvPowerSeries.coe_substAlgHom]

theorem coeff_prod_firstAxisSubstitution_pow (d : Fin S.g →₀ ℕ) (m : ℕ) :
    PowerSeries.coeff m (d.prod fun i k => firstAxisSubstitution S i ^ k) = if d = Finsupp.single 0 m then 1 else 0 := by
  classical
  by_cases hd : ∀ l : Fin S.e, d l.succ = 0
  · have hds : d = Finsupp.single 0 (d 0) := by
      ext i
      refine Fin.cases ?_ (fun l => ?_) i
      · simp
      · rw [hd l, Finsupp.single_apply, if_neg (Fin.succ_ne_zero l).symm]
    have h0 : firstAxisSubstitution S 0 = PowerSeries.X := if_pos rfl
    rw [hds, Finsupp.prod_single_index (by simp), h0, PowerSeries.coeff_X_pow]
    by_cases hm : m = d 0
    · simp [hm]
    · rw [if_neg hm, if_neg]
      intro h
      exact hm (Finsupp.single_injective 0 h).symm
  · push Not at hd
    obtain ⟨l, hl⟩ := hd
    have h0 : (d.prod fun i k => firstAxisSubstitution S i ^ k) = 0 := by
      apply Finset.prod_eq_zero (i := l.succ) (Finsupp.mem_support_iff.2 hl)
      simp only [firstAxisSubstitution, if_neg (Fin.succ_ne_zero l)]
      exact zero_pow hl
    rw [h0, map_zero, if_neg]
    intro h
    apply hl
    rw [h, Finsupp.single_apply, if_neg (Fin.succ_ne_zero l).symm]

theorem coeff_r0 (f : S.PS) (m : ℕ) :
    PowerSeries.coeff m (firstAxisRestriction S f) = MvPowerSeries.coeff (Finsupp.single 0 m) f := by
  classical
  rw [firstAxisRestriction_apply]
  show MvPowerSeries.coeff (Finsupp.single () m) (MvPowerSeries.subst (firstAxisSubstitution S) f) = _
  rw [MvPowerSeries.coeff_subst (pt_has S)]
  have ht : ∀ d : Fin S.g →₀ ℕ, MvPowerSeries.coeff d f •
      MvPowerSeries.coeff (Finsupp.single () m) (d.prod fun i k => firstAxisSubstitution S i ^ k) =
        if d = Finsupp.single 0 m then MvPowerSeries.coeff d f else 0 := by
    intro d
    rw [show MvPowerSeries.coeff (Finsupp.single () m) (d.prod fun i k => firstAxisSubstitution S i ^ k) =
      PowerSeries.coeff m (d.prod fun i k => firstAxisSubstitution S i ^ k) from rfl, coeff_prod_firstAxisSubstitution_pow]
    split_ifs <;> simp
  simp_rw [ht]
  rw [finsum_eq_single _ (Finsupp.single 0 m) (fun d hd => if_neg hd), if_pos rfl]

theorem r0_C (c : Cp) : firstAxisRestriction S (MvPowerSeries.C c) = PowerSeries.C c := by
  ext m
  rw [coeff_r0, MvPowerSeries.coeff_C, PowerSeries.coeff_C]
  by_cases hm : m = 0
  · subst hm; simp
  · rw [if_neg hm, if_neg]
    intro h
    exact hm (Finsupp.single_eq_zero.1 h)

theorem r0_X0 : firstAxisRestriction S (MvPowerSeries.X 0) = PowerSeries.X := by
  rw [firstAxisRestriction_apply, MvPowerSeries.subst_X (pt_has S)]
  simp [firstAxisSubstitution]

theorem curveRestriction_X_succ (l : Fin S.e) : firstAxisRestriction S (MvPowerSeries.X l.succ) = 0 := by
  rw [firstAxisRestriction_apply, MvPowerSeries.subst_X (pt_has S)]
  simp [firstAxisSubstitution, Fin.succ_ne_zero]

theorem r0_expLin (lam : Fin S.g → Cp) : firstAxisRestriction S (S.expLin lam) = es (lam 0) := by
  ext m
  rw [coeff_r0, aedeca_coeff_expLin, es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    Fin.prod_univ_succ]
  simp [div_eq_mul_inv]

def exponentialCurveRestriction (n : ℕ) : S.Ainf →+* PowerSeries Cp :=
  (PowerSeries.rescale ((p : Cp) ^ n)).comp ((firstAxisRestriction S).comp (ainfTaylorHom S 1 (fun _ _ => AddChar.one_apply _)))

theorem exponentialCurveRestriction_mono_apply (n : ℕ) (a : padicRationalSpace p S.h) (f : S.PS) :
    exponentialCurveRestriction S n (S.mono a f) = es ((p : Cp) ^ n * S.be a) * PowerSeries.rescale ((p : Cp) ^ n) (firstAxisRestriction S f) := by
  simp only [exponentialCurveRestriction, RingHom.comp_apply, ainfTaylorHom_mono, AddChar.one_apply, map_one, one_mul, map_mul,
    r0_expLin, rescaling_rescale_es]
  rfl

end
end AbsoluteGrothendieck.W71.Ti
