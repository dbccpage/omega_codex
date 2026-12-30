import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.RestrictionSplitting.RestrictionToCurve
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.RestrictionSplitting.SeriesDecomposition
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.IsogenyComponents

namespace AbsoluteGrothendieck.W71.Ti
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem
noncomputable section

theorem eq_of_firstVariableQuotient_recursion {K : Type*} [CommRing K] {d : ℕ} (M : Set (MvPowerSeries (Fin d) K))
    (E F : MvPowerSeries (Fin d) K → PowerSeries K) (hM : ∀ f ∈ M, ∀ i, firstVariableQuotient f i ∈ M)
    (ξ : Fin d → PowerSeries K) (hξ : ∀ i, PowerSeries.constantCoeff (ξ i) = 0)
    (hE : ∀ f ∈ M, E f = PowerSeries.C (MvPowerSeries.constantCoeff f) + ∑ i, ξ i * E (firstVariableQuotient f i))
    (hF : ∀ f ∈ M, F f = PowerSeries.C (MvPowerSeries.constantCoeff f) + ∑ i, ξ i * F (firstVariableQuotient f i)) :
    ∀ f ∈ M, E f = F f := by
  have key : ∀ k : ℕ, ∀ f ∈ M, (PowerSeries.X : PowerSeries K) ^ k ∣ E f - F f := by
    intro k
    induction k with
    | zero => intro f _; simp
    | succ k ih =>
      intro f hf
      rw [hE f hf, hF f hf, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun i _ => ?_
      rw [← mul_sub, pow_succ']
      exact mul_dvd_mul (PowerSeries.X_dvd_iff.2 (hξ i)) (ih _ (hM f hf i))
  intro f hf
  refine sub_eq_zero.1 (PowerSeries.ext fun m => ?_)
  rw [map_zero]
  exact (PowerSeries.X_pow_dvd_iff.1 (key (m + 1) f hf)) m (Nat.lt_succ_self m)

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S}

theorem rescale_const (c : Cp) (g : PowerSeries Cp) :
    PowerSeries.constantCoeff (PowerSeries.rescale c g) = PowerSeries.constantCoeff g := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_rescale, pow_zero, one_mul]

theorem constantCoeff_exponentialCurveRestriction (n : ℕ) (x : S.Ainf) : PowerSeries.constantCoeff (exponentialCurveRestriction S n x) = L.ev x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz, map_add]
  | single a f =>
    show PowerSeries.constantCoeff (exponentialCurveRestriction S n (S.mono a f)) = L.ev (S.mono a f)
    rw [exponentialCurveRestriction_mono_apply, L.ev_mono, map_mul, es, rescale_const, rescale_const,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_exp,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_r0, Finsupp.single_zero,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp

theorem restriction_be_zero : S.be 0 = 0 := by
  unfold W4Base.be
  simp

variable (Y : leafFunctionData S L)

theorem ex_jtC (n : ℕ) (hn : L.n0 ≤ n) (c : Cp) :
    exponentialCurveRestriction S n (Y.jt n (MvPowerSeries.C c)) = PowerSeries.C c := by
  rw [Y.jt_C n hn, exponentialCurveRestriction_mono_apply, restriction_be_zero, mul_zero, expSeries_zero₅, one_mul, r0_C, powerSeries_rescale_C₂]

def levelCurve₂ (n : ℕ) : Fin S.g → PowerSeries Cp := fun i => exponentialCurveRestriction S n (Y.jt n (MvPowerSeries.X i))

theorem X_mem_integralPowerSeries₅ (i : Fin S.g) : (MvPowerSeries.X i : S.PS) ∈ S.integralPowerSeries := by
  intro I
  rw [MvPowerSeries.coeff_X]
  split_ifs <;> simp

theorem xi_const (n : ℕ) (hn : L.n0 ≤ n) (i : Fin S.g) : PowerSeries.constantCoeff (levelCurve₂ Y n i) = 0 := by
  rw [levelCurve₂, constantCoeff_exponentialCurveRestriction (L := L), Y.levelRestriction_integral n hn ⟨_, X_mem_integralPowerSeries₅ i⟩, L.j_ev]
  simp

theorem restriction_jt_zero (n : ℕ) (hn : L.n0 ≤ n) : Y.jt n 0 = 0 := by
  have h := Y.jt_C n hn 0
  rw [map_zero] at h
  rw [h]
  simp [W4Base.mono]

theorem restriction_jt_sum (n : ℕ) (hn : L.n0 ≤ n) {ι : Type*} (s : Finset ι) (x : ι → S.PS)
    (hx : ∀ i, x i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) : Y.jt n (∑ i ∈ s, x i) = ∑ i ∈ s, Y.jt n (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [restriction_jt_zero Y n hn]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Y.jt_add n hn _ (hx a) _ (Subring.sum_mem _ fun i _ => hx i), ih]

theorem curveRestriction_jt_eq_subst (n : ℕ) (hn : L.n0 ≤ n) (f : S.PS) (hf : f ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) :
    exponentialCurveRestriction S n (Y.jt n f) = MvPowerSeries.subst (levelCurve₂ Y n) f := by
  have hr := (radii_pos' (Y.rho_mem n)).1
  have hξ : MvPowerSeries.HasSubst (levelCurve₂ Y n) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (xi_const Y n hn)
  have hM : ∀ f ∈ (tateAlgebraEqualRadius Cp S.g (Y.rho n) : Set S.PS), ∀ i, firstVariableQuotient f i ∈ (tateAlgebraEqualRadius Cp S.g (Y.rho n) : Set S.PS) :=
    fun f hf i => part_restr hr hf i
  refine eq_of_firstVariableQuotient_recursion _ (fun f => exponentialCurveRestriction S n (Y.jt n f)) (MvPowerSeries.subst (levelCurve₂ Y n)) hM (levelCurve₂ Y n)
    (xi_const Y n hn) (fun f hf => ?_) (fun f hf => ?_) f hf
  · have hC : (MvPowerSeries.C (MvPowerSeries.constantCoeff f) : S.PS) ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) :=
      MvPowerSeries.isRestricted_C _ _
    have hX : ∀ i, (MvPowerSeries.X i : S.PS) ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) :=
      fun i => mem_tateAlgebraEqualRadius_of_integralPowerSeries (Y.rho_mem n) (X_mem_integralPowerSeries₅ i)
    have hXp : ∀ i, MvPowerSeries.X i * firstVariableQuotient f i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) :=
      fun i => Subring.mul_mem _ (hX i) (hM f hf i)
    conv_lhs => rw [eq_C_add_sum_X_mul_firstVariableQuotient f]
    rw [Y.jt_add n hn _ hC _ (Subring.sum_mem _ fun i _ => hXp i), restriction_jt_sum Y n hn _ _ hXp, map_add,
      ex_jtC Y n hn, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [Y.jt_mul n hn _ (hX i) _ (hM f hf i), map_mul]
    rfl
  · conv_lhs => rw [eq_C_add_sum_X_mul_firstVariableQuotient f]
    rw [← MvPowerSeries.coe_substAlgHom hξ, map_add, map_sum, MvPowerSeries.coe_substAlgHom,
      MvPowerSeries.subst_C]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [← MvPowerSeries.coe_substAlgHom hξ, map_mul, MvPowerSeries.coe_substAlgHom,
      MvPowerSeries.subst_X hξ]

end
end AbsoluteGrothendieck.W71.Ti
