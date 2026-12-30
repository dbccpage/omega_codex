import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.TaylorSeries

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J MvPowerSeries Filter Topology

noncomputable section

section Root

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem norm_eq_one_of_pow_prime_pow_eq_one {m : ℕ} {ze : Fin h → ℂ_[p]} (hze : ∀ i, ze i ^ (p ^ m) = 1) (i : Fin h) :
    ‖ze i‖ = 1 := by
  have h1 : ‖ze i‖ ^ (p ^ m) = 1 := by rw [← norm_pow, hze i, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _)
    (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).1 h1

theorem one_add_sub_one_pow_prime_pow_eq_one {m : ℕ} {ze : Fin h → ℂ_[p]} (hze : ∀ i, ze i ^ (p ^ m) = 1) :
    ∀ i, (1 + (ze i - 1)) ^ (p ^ m) = 1 := fun i => by rw [add_sub_cancel, hze i]

theorem norm_sub_one_lt_one_of_pow_prime_pow_eq_one {m : ℕ} {ze : Fin h → ℂ_[p]} (hze : ∀ i, ze i ^ (p ^ m) = 1) (i : Fin h) :
    ‖ze i - 1‖ < 1 :=
  AbsoluteGrothendieck.PolydiscTaylorSeries.Gd.sub_root_norm m (fun i => ze i - 1) (one_add_sub_one_pow_prime_pow_eq_one hze) i

theorem norm_sub_one_le_one_of_pow_prime_pow_eq_one {m : ℕ} {ze : Fin h → ℂ_[p]} (hze : ∀ i, ze i ^ (p ^ m) = 1) (i : Fin h) :
    ‖ze i - 1‖ ≤ 1 := (norm_sub_one_lt_one_of_pow_prime_pow_eq_one hze i).le

theorem rad_exists {m : ℕ} {ze : Fin h → ℂ_[p]} (hze : ∀ i, ze i ^ (p ^ m) = 1) {x : ℝ}
    (hx : x < 1) : ∃ k : ℕ, x ≤ torsionPointRadius p k ∧ ∀ i, ‖ze i - 1‖ ≤ torsionPointRadius p k := by
  classical
  by_cases hh : h = 0
  · subst hh
    obtain ⟨k, hk⟩ := exists_le_rho_of_lt_one (p := p) hx
    exact ⟨k, hk, fun i => i.elim0⟩
  · have hne : (Finset.univ : Finset (Fin h)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hh⟩, Finset.mem_univ _⟩
    have hlt : Finset.univ.sup' hne (fun i => ‖ze i - 1‖) < 1 :=
      (Finset.sup'_lt_iff hne).2 fun i _ => norm_sub_one_lt_one_of_pow_prime_pow_eq_one hze i
    obtain ⟨k, hk⟩ := exists_le_rho_of_lt_one (p := p) (max_lt hx hlt)
    refine ⟨k, (le_max_left _ _).trans hk, fun i => ?_⟩
    exact (Finset.le_sup' (fun i => ‖ze i - 1‖) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans hk)

end Root

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d' e' : ℕ} {act' : padicInertiaSubgroup p →* (padicRationalSpace p (d' + 1 + e') ≃ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e'))}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])} {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} {h : ℕ}

def quotientBasisImage (O : baseLyingOverHodgeTateDatum d' e' act' c' up' S) (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e'))
    (i : Fin h) : padicRationalSpace p S.h :=
  q (Pi.single i 1) ∘ Fin.cast O.hh

def preservesLattice (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) : Prop :=
  ∀ a : padicRationalSpace p h, (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖q a i‖ ≤ 1

theorem single_norm (i k : Fin h) : ‖(Pi.single i (1 : ℚ_[p]) : padicRationalSpace p h) k‖ ≤ 1 := by
  rw [Pi.single_apply]
  split_ifs <;> simp

theorem comp_cast_mem_lat_zero (O : baseLyingOverHodgeTateDatum d' e' act' c' up' S) {b : padicRationalSpace p (d' + 1 + e')}
    (hb : ∀ i, ‖b i‖ ≤ 1) : b ∘ Fin.cast O.hh ∈ S.lat 0 := by
  intro k
  rw [pow_zero]
  exact hb _

theorem quotientBasisImage_lat (O : baseLyingOverHodgeTateDatum d' e' act' c' up' S) {q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')}
    (hq : preservesLattice q) (i : Fin h) : quotientBasisImage O q i ∈ S.lat 0 :=
  comp_cast_mem_lat_zero O (hq _ (single_norm i))

variable (O : baseLyingOverHodgeTateDatum d' e' act' c' up' S) (Y : leafFunctionData S L)
  (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) (ze : Fin h → ℂ_[p])

theorem torsionSubstVar_eq_C_mul (i : Fin h) :
    torsionSubstVar O Y q ze i = C (O.io (ze i)) * (Y.ua (quotientBasisImage O q i) - 1) := rfl

theorem constantCoeff_torsionSubstVar (hq : preservesLattice q) (i : Fin h) : constantCoeff (torsionSubstVar O Y q ze i) = 0 := by
  rw [torsionSubstVar_eq_C_mul, map_mul, map_sub, Y.unit_constantCoeff _ (quotientBasisImage_lat O hq i), map_one, sub_self, mul_zero]

theorem norm_coeff_torsionSubstVar_le_one {m : ℕ} (hze : ∀ i, ze i ^ (p ^ m) = 1) (hq : preservesLattice q) (i : Fin h)
    (I : Fin S.g →₀ ℕ) : ‖coeff I (torsionSubstVar O Y q ze i)‖ ≤ 1 := by
  rw [torsionSubstVar_eq_C_mul, coeff_C_mul, norm_mul, O.io_norm, norm_eq_one_of_pow_prime_pow_eq_one hze, one_mul]
  exact S.integralPowerSeries.sub_mem (Y.unit_integral _ (quotientBasisImage_lat O hq i)) S.integralPowerSeries.one_mem I

theorem hasSubst_torsionSubstVar (hq : preservesLattice q) : HasSubst (torsionSubstVar O Y q ze) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_torsionSubstVar O Y q ze hq)

def torsionSubstHom (hq : preservesLattice q) : padicComplexPowerSeries p h →+* S.PS :=
  (substAlgHom (R := Cp) (hasSubst_torsionSubstVar O Y q ze hq)).toRingHom.comp (MvPowerSeries.map O.io)

theorem torsionSubstHom_apply (hq : preservesLattice q) (F : padicComplexPowerSeries p h) :
    torsionSubstHom O Y q ze hq F = subst (torsionSubstVar O Y q ze) (MvPowerSeries.map O.io F) := by
  simp [torsionSubstHom, coe_substAlgHom]

theorem torsionPullbackCp_eq_subst (f : padicComplexPowerSeries p h) :
    torsionPullbackCp O Y q ze f =
      subst (torsionSubstVar O Y q ze) (MvPowerSeries.map O.io (taylorSeriesAt (fun i => ze i - 1) f)) := rfl

theorem torsionPullbackCp_eq_subst_taylor (hq : preservesLattice q) (f : padicComplexPowerSeries p h) :
    torsionPullbackCp O Y q ze f = torsionSubstHom O Y q ze hq (taylorSeriesAt (fun i => ze i - 1) f) := by
  rw [torsionSubstHom_apply]; rfl

theorem torsionPullbackZp_eq_torsionPullbackCp (f : padicIntMvPowerSeries p h) :
    torsionPullbackZp O Y q ze f = torsionPullbackCp O Y q ze (MvPowerSeries.map (rankOneBaseCp p).ι f) := rfl

section Ring

variable {O Y q ze} {r : ℝ}

theorem torsionPullbackCp_add (hq : preservesLattice q) (hr : 0 < r) (hz : ∀ i, ‖ze i - 1‖ ≤ r)
    {f f' : padicComplexPowerSeries p h} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) (hf' : f' ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    torsionPullbackCp O Y q ze (f + f') = torsionPullbackCp O Y q ze f + torsionPullbackCp O Y q ze f' := by
  rw [torsionPullbackCp_eq_subst_taylor O Y q ze hq, torsionPullbackCp_eq_subst_taylor O Y q ze hq, torsionPullbackCp_eq_subst_taylor O Y q ze hq,
    taylorSeriesAt_add hr hz hf hf', map_add]

theorem torsionPullbackCp_mul (hq : preservesLattice q) (hr : 0 < r) (hz : ∀ i, ‖ze i - 1‖ ≤ r)
    {f f' : padicComplexPowerSeries p h} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) (hf' : f' ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    torsionPullbackCp O Y q ze (f * f') = torsionPullbackCp O Y q ze f * torsionPullbackCp O Y q ze f' := by
  rw [torsionPullbackCp_eq_subst_taylor O Y q ze hq, torsionPullbackCp_eq_subst_taylor O Y q ze hq, torsionPullbackCp_eq_subst_taylor O Y q ze hq,
    taylorSeriesAt_mul hr hz hf hf', map_mul]

theorem torsionPullbackCp_C (hq : preservesLattice q) (a : ℂ_[p]) : torsionPullbackCp O Y q ze (C a) = C (O.io a) := by
  rw [torsionPullbackCp_eq_subst_taylor O Y q ze hq, taylorShift_C, torsionSubstHom_apply, MvPowerSeries.map_C, subst_C]

theorem torsionPullbackCp_one (hq : preservesLattice q) : torsionPullbackCp O Y q ze 1 = 1 := by
  have := torsionPullbackCp_C (O := O) (Y := Y) (ze := ze) hq 1
  rwa [map_one, map_one] at this

theorem torsionPullbackCp_X (hq : preservesLattice q) (hr : 0 < r) (hz : ∀ i, ‖ze i - 1‖ ≤ r) (i : Fin h) :
    torsionPullbackCp O Y q ze (X i) = C (O.io (ze i)) * Y.ua (quotientBasisImage O q i) - 1 := by
  rw [torsionPullbackCp_eq_subst_taylor O Y q ze hq, taylorShift_X hr hz i, map_add, torsionSubstHom_apply, torsionSubstHom_apply,
    MvPowerSeries.map_C, subst_C, MvPowerSeries.map_X, subst_X (hasSubst_torsionSubstVar O Y q ze hq),
    torsionSubstVar_eq_C_mul, map_sub, map_one, map_sub, map_one]
  ring

theorem torsionPullbackCp_sub (hq : preservesLattice q) (hr : 0 < r) (hz : ∀ i, ‖ze i - 1‖ ≤ r)
    {f f' : padicComplexPowerSeries p h} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r) (hf' : f' ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    torsionPullbackCp O Y q ze (f - f') = torsionPullbackCp O Y q ze f - torsionPullbackCp O Y q ze f' := by
  have h1 := torsionPullbackCp_add (O := O) (Y := Y) hq hr hz (sub_mem hf hf') hf'
  rw [sub_add_cancel] at h1
  rw [h1, add_sub_cancel_right]

theorem torsionPullbackCp_mem_and_gaussNorm_le (hq : preservesLattice q) {m : ℕ} (hze : ∀ i, ze i ^ (p ^ m) = 1) {r' : ℝ}
    (hr : 0 < r) (hrr : r ≤ r') (hr1 : r' < 1) (hz : ∀ i, ‖ze i - 1‖ ≤ r') {f : padicComplexPowerSeries p h}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] h r') :
    torsionPullbackCp O Y q ze f ∈ tateAlgebraEqualRadius Cp S.g r ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r) (torsionPullbackCp O Y q ze f) ≤
        polyradiusGaussNorm (fun _ : Fin h => r') f := by
  obtain ⟨h1, h2⟩ := taylorSeriesAt_mem_and_gaussNorm_le hr hrr hz hf
  obtain ⟨h3, h4⟩ := AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.map_tate O.io O.io_norm h1
  obtain ⟨h5, h6⟩ := AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.subst_tate (constantCoeff_torsionSubstVar O Y q ze hq)
    (norm_coeff_torsionSubstVar_le_one O Y q ze hze hq) hr (lt_of_le_of_lt hrr hr1) h3
  rw [torsionPullbackCp_eq_subst]
  exact ⟨h5, h6.trans (h4.le.trans h2)⟩

theorem torsionPullbackCp_mem_integralPowerSeries (hq : preservesLattice q) {m : ℕ} (hze : ∀ i, ze i ^ (p ^ m) = 1) {f : padicComplexPowerSeries p h}
    (hf : ∀ J, ‖coeff J f‖ ≤ 1) : torsionPullbackCp O Y q ze f ∈ S.integralPowerSeries := by
  intro I
  rw [torsionPullbackCp_eq_subst]
  refine AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃.norm_coeff_subst_le_one (constantCoeff_torsionSubstVar O Y q ze hq) (norm_coeff_torsionSubstVar_le_one O Y q ze hze hq)
    (fun J => ?_) I
  rw [coeff_map, O.io_norm]
  exact norm_coeff_taylorSeriesAt_le_one (norm_sub_one_le_one_of_pow_prime_pow_eq_one hze) hf J

end Ring

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset
