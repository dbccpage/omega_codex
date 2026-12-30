import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.Pullback
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.TorsionPullback.Statement


namespace AbsoluteGrothendieck.W71.TorsionTranslateSplitting

open AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J MvPowerSeries Filter Topology

noncomputable section

section Root

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

end Root

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d' e' : ℕ} {act' : OpenInertiaAction p (d' + 1 + e')}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])} {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} {h : ℕ}

theorem cast_lat (O : openImageBaseOver d' e' act' c' up' S) {b : padicRationalSpace p (d' + 1 + e')}
    (hb : ∀ i, ‖b i‖ ≤ 1) : b ∘ Fin.cast O.hh ∈ S.lat 0 := by
  intro k
  rw [pow_zero]
  exact hb _

theorem b_lat (O : openImageBaseOver d' e' act' c' up' S) {q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')}
    (hq : preservesLattice q) (i : Fin h) : cg_b O q i ∈ S.lat 0 :=
  cast_lat O (hq _ (single_norm i))

variable (O : openImageBaseOver d' e' act' c' up' S) (Y : leafFunctionData S L)
  (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) (ze : Fin h → ℂ_[p])

theorem torsionCosetSubst_eq_C_mul_ua_sub_one (i : Fin h) :
    torsionCosetSubst O Y q ze i = C (O.io (ze i)) * (Y.ua (cg_b O q i) - 1) := rfl

theorem constantCoeff_torsionCosetSubst (hq : preservesLattice q) (i : Fin h) : constantCoeff (torsionCosetSubst O Y q ze i) = 0 := by
  rw [torsionCosetSubst_eq_C_mul_ua_sub_one, map_mul, map_sub, Y.unit_constantCoeff _ (b_lat O hq i), map_one, sub_self, mul_zero]

theorem norm_coeff_torsionCosetSubst_le_one {m : ℕ} (hze : ∀ i, ze i ^ (p ^ m) = 1) (hq : preservesLattice q) (i : Fin h)
    (I : Fin S.g →₀ ℕ) : ‖coeff I (torsionCosetSubst O Y q ze i)‖ ≤ 1 := by
  rw [torsionCosetSubst_eq_C_mul_ua_sub_one, coeff_C_mul, norm_mul, O.io_norm, norm_eq_one_of_pow_prime_pow_eq_one hze, one_mul]
  exact S.integralPowerSeries.sub_mem (Y.unit_integral _ (b_lat O hq i)) S.integralPowerSeries.one_mem I

theorem hasSubst_torsionCosetSubst (hq : preservesLattice q) : HasSubst (torsionCosetSubst O Y q ze) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_torsionCosetSubst O Y q ze hq)

def translateSubstHom (hq : preservesLattice q) : padicComplexPowerSeries p h →+* S.PS :=
  (substAlgHom (R := Cp) (hasSubst_torsionCosetSubst O Y q ze hq)).toRingHom.comp (MvPowerSeries.map O.io)

theorem translateSubstHom_apply (hq : preservesLattice q) (F : padicComplexPowerSeries p h) :
    translateSubstHom O Y q ze hq F = subst (torsionCosetSubst O Y q ze) (MvPowerSeries.map O.io F) := by
  simp [translateSubstHom, coe_substAlgHom]

theorem torsionCosetPullback_eq_subst (f : padicComplexPowerSeries p h) :
    torsionCosetPullback O Y q ze f =
      subst (torsionCosetSubst O Y q ze) (MvPowerSeries.map O.io (taylorSeriesAt (fun i => ze i - 1) f)) := rfl

theorem torsionCosetPullback_eq_translateSubstHom (hq : preservesLattice q) (f : padicComplexPowerSeries p h) :
    torsionCosetPullback O Y q ze f = translateSubstHom O Y q ze hq (taylorSeriesAt (fun i => ze i - 1) f) := by
  rw [translateSubstHom_apply]; rfl

theorem pullZ_eq (f : padicIntMvPowerSeries p h) :
    torsionCosetPullbackPadicInt O Y q ze f = torsionCosetPullback O Y q ze (MvPowerSeries.map (rankOneBaseCp p).ι f) := rfl

section Ring

variable {O Y q ze} {r : ℝ}

theorem torsionCosetPullback_add (hq : preservesLattice q) (hr : 0 < r) (hz : ∀ i, ‖ze i - 1‖ ≤ r)
    {f f' : padicComplexPowerSeries p h} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) (hf' : f' ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    torsionCosetPullback O Y q ze (f + f') = torsionCosetPullback O Y q ze f + torsionCosetPullback O Y q ze f' := by
  rw [torsionCosetPullback_eq_translateSubstHom O Y q ze hq, torsionCosetPullback_eq_translateSubstHom O Y q ze hq, torsionCosetPullback_eq_translateSubstHom O Y q ze hq,
    taylorSeriesAt_add hr hz hf hf', map_add]

theorem torsionCosetPullback_mul (hq : preservesLattice q) (hr : 0 < r) (hz : ∀ i, ‖ze i - 1‖ ≤ r)
    {f f' : padicComplexPowerSeries p h} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) (hf' : f' ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    torsionCosetPullback O Y q ze (f * f') = torsionCosetPullback O Y q ze f * torsionCosetPullback O Y q ze f' := by
  rw [torsionCosetPullback_eq_translateSubstHom O Y q ze hq, torsionCosetPullback_eq_translateSubstHom O Y q ze hq, torsionCosetPullback_eq_translateSubstHom O Y q ze hq,
    taylorSeriesAt_mul hr hz hf hf', map_mul]

theorem P_C (hq : preservesLattice q) (a : ℂ_[p]) : torsionCosetPullback O Y q ze (C a) = C (O.io a) := by
  rw [torsionCosetPullback_eq_translateSubstHom O Y q ze hq, taylorShift_C, translateSubstHom_apply, MvPowerSeries.map_C, subst_C]

theorem torsionCosetPullback_one (hq : preservesLattice q) : torsionCosetPullback O Y q ze 1 = 1 := by
  have := P_C (O := O) (Y := Y) (ze := ze) hq 1
  rwa [map_one, map_one] at this

theorem P_X (hq : preservesLattice q) (hr : 0 < r) (hz : ∀ i, ‖ze i - 1‖ ≤ r) (i : Fin h) :
    torsionCosetPullback O Y q ze (X i) = C (O.io (ze i)) * Y.ua (cg_b O q i) - 1 := by
  rw [torsionCosetPullback_eq_translateSubstHom O Y q ze hq, taylorShift_X hr hz i, map_add, translateSubstHom_apply, translateSubstHom_apply,
    MvPowerSeries.map_C, subst_C, MvPowerSeries.map_X, subst_X (hasSubst_torsionCosetSubst O Y q ze hq),
    torsionCosetSubst_eq_C_mul_ua_sub_one, map_sub, map_one, map_sub, map_one]
  ring

theorem torsionCosetPullback_sub (hq : preservesLattice q) (hr : 0 < r) (hz : ∀ i, ‖ze i - 1‖ ≤ r)
    {f f' : padicComplexPowerSeries p h} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) (hf' : f' ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    torsionCosetPullback O Y q ze (f - f') = torsionCosetPullback O Y q ze f - torsionCosetPullback O Y q ze f' := by
  have h1 := torsionCosetPullback_add (O := O) (Y := Y) hq hr hz (sub_mem hf hf') hf'
  rw [sub_add_cancel] at h1
  rw [h1, add_sub_cancel_right]

theorem gaussNorm_torsionCosetPullback_le (hq : preservesLattice q) {m : ℕ} (hze : ∀ i, ze i ^ (p ^ m) = 1) {r' : ℝ}
    (hr : 0 < r) (hrr : r ≤ r') (hr1 : r' < 1) (hz : ∀ i, ‖ze i - 1‖ ≤ r') {f : padicComplexPowerSeries p h}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r') :
    torsionCosetPullback O Y q ze f ∈ tateAlgebraEqualRadius Cp S.g r ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r) (torsionCosetPullback O Y q ze f) ≤
        polyradiusGaussNorm (fun _ : Fin h => r') f := by
  obtain ⟨h1, h2⟩ := taylorSeriesAt_mem_and_gaussNorm_le hr hrr hz hf
  obtain ⟨h3, h4⟩ := AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.map_tate O.io O.io_norm h1
  obtain ⟨h5, h6⟩ := AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.subst_tate (constantCoeff_torsionCosetSubst O Y q ze hq)
    (norm_coeff_torsionCosetSubst_le_one O Y q ze hze hq) hr (lt_of_le_of_lt hrr hr1) h3
  rw [torsionCosetPullback_eq_subst]
  exact ⟨h5, h6.trans (h4.le.trans h2)⟩

theorem torsionCosetPullback_mem_integralPowerSeries (hq : preservesLattice q) {m : ℕ} (hze : ∀ i, ze i ^ (p ^ m) = 1) {f : padicComplexPowerSeries p h}
    (hf : ∀ J, ‖coeff J f‖ ≤ 1) : torsionCosetPullback O Y q ze f ∈ S.integralPowerSeries := by
  intro I
  rw [torsionCosetPullback_eq_subst]
  refine AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.norm_coeff_subst_le_one (constantCoeff_torsionCosetSubst O Y q ze hq) (norm_coeff_torsionCosetSubst_le_one O Y q ze hze hq)
    (fun J => ?_) I
  rw [coeff_map, O.io_norm]
  exact norm_coeff_taylorSeriesAt_le_one (norm_sub_one_le_one_of_pow_prime_pow_eq_one hze) hf J

end Ring

end

end AbsoluteGrothendieck.W71.TorsionTranslateSplitting
