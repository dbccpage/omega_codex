import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.TwoVariableSeries.GaussNormWeights

namespace AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm Filter Topology Matrix
noncomputable section

section Gauss
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] {r ρ : ℝ}

theorem toPl_map_add (f g : MvPowerSeries (Fin 2) K) : toPlaneSeries (f + g) = toPlaneSeries f + toPlaneSeries g := by
  rw [← twoVarSeriesHom_eq_toPlaneSeries, ← twoVarSeriesHom_eq_toPlaneSeries, ← twoVarSeriesHom_eq_toPlaneSeries, map_add]

theorem toPl_map_mul (f g : MvPowerSeries (Fin 2) K) : toPlaneSeries (f * g) = toPlaneSeries f * toPlaneSeries g := by
  rw [← twoVarSeriesHom_eq_toPlaneSeries, ← twoVarSeriesHom_eq_toPlaneSeries, ← twoVarSeriesHom_eq_toPlaneSeries, map_mul]

theorem toPl_map_zero : toPlaneSeries (0 : MvPowerSeries (Fin 2) K) = 0 := by
  rw [← twoVarSeriesHom_eq_toPlaneSeries, map_zero]

theorem T2_ring (hr : 0 < r) (hρ : 0 < ρ) : ∃ S : Subring (IteratedPowerSeries K), ∀ f, f ∈ S ↔ T2 r ρ f := by
  obtain ⟨e, he, -⟩ := exists_equiv_eq_toPl (K := K)
  refine ⟨(polyradiusTateAlgebra K 2 ![r, ρ]).comap e.symm.toRingHom, fun f => ?_⟩
  rw [Subring.mem_comap]
  have : f = toPlaneSeries (e.symm f) := by rw [← he, RingEquiv.apply_symm_apply]
  conv_rhs => rw [this]
  exact ((T2_iff hr hρ _).1).symm

theorem g2_add (hr : 0 < r) (hρ : 0 < ρ) {f g : IteratedPowerSeries K} (hf : T2 r ρ f) (hg : T2 r ρ g) :
    g2 r ρ (f + g) ≤ max (g2 r ρ f) (g2 r ρ g) := by
  obtain ⟨F, rfl⟩ := toPl_surjective f
  obtain ⟨G, rfl⟩ := toPl_surjective g
  rw [← toPl_map_add, (T2_iff hr hρ _).2, (T2_iff hr hρ _).2, (T2_iff hr hρ _).2]
  exact polyradiusGaussNorm_add_le_max (radii_fin_two_pos hr hρ) ((T2_iff hr hρ _).1.mp hf) ((T2_iff hr hρ _).1.mp hg)

theorem g2_mul (hr : 0 < r) (hρ : 0 < ρ) {f g : IteratedPowerSeries K} (hf : T2 r ρ f) (hg : T2 r ρ g) :
    g2 r ρ (f * g) = g2 r ρ f * g2 r ρ g := by
  obtain ⟨F, rfl⟩ := toPl_surjective f
  obtain ⟨G, rfl⟩ := toPl_surjective g
  rw [← toPl_map_mul, (T2_iff hr hρ _).2, (T2_iff hr hρ _).2, (T2_iff hr hρ _).2]
  exact polyradiusGaussNorm_mul (radii_fin_two_pos hr hρ) ((T2_iff hr hρ _).1.mp hf) ((T2_iff hr hρ _).1.mp hg)

theorem g2_eq_zero (hr : 0 < r) (hρ : 0 < ρ) {f : IteratedPowerSeries K} (hf : T2 r ρ f) : g2 r ρ f = 0 ↔ f = 0 := by
  obtain ⟨F, rfl⟩ := toPl_surjective f
  rw [(T2_iff hr hρ _).2, polyradiusGaussNorm_eq_zero_iff (radii_fin_two_pos hr hρ) ((T2_iff hr hρ _).1.mp hf)]
  constructor
  · rintro rfl; exact toPl_map_zero
  · intro h; exact toPl_injective (h.trans toPl_map_zero.symm)

theorem twoVarTate_planeConst_and_gaussNorm (hr : 0 < r) (hρ : 0 < ρ) (a : K) : T2 r ρ (kC a) ∧ g2 r ρ (kC a) = ‖a‖ := by
  obtain ⟨e, he, hC, -, -⟩ := exists_equiv_eq_toPl (K := K)
  rw [← hC, he, (T2_iff hr hρ _).1, (T2_iff hr hρ _).2]
  exact ⟨MvPowerSeries.isRestricted_C _ a, polyradiusGaussNorm_C _ a⟩

theorem T2_X (hr : 0 < r) (hρ : 0 < ρ) : T2 r ρ (PowerSeries.X : IteratedPowerSeries K) ∧ g2 r ρ (PowerSeries.X : IteratedPowerSeries K) = r := by
  obtain ⟨e, he, -, hX, -⟩ := exists_equiv_eq_toPl (K := K)
  rw [← hX, he, (T2_iff hr hρ _).1, (T2_iff hr hρ _).2]
  exact ⟨MvPowerSeries.isRestricted_monomial _ _ 1, by simpa using polyradiusGaussNorm_X (C' := K) (radii_fin_two_pos hr hρ) 0⟩

theorem T2_C_X (hr : 0 < r) (hρ : 0 < ρ) : T2 r ρ (PowerSeries.C PowerSeries.X : IteratedPowerSeries K) := by
  obtain ⟨e, he, -, -, hY⟩ := exists_equiv_eq_toPl (K := K)
  rw [← hY, he, (T2_iff hr hρ _).1]
  exact MvPowerSeries.isRestricted_monomial _ _ 1

theorem T2_mono {r' ρ' : ℝ} (hr : 0 < r') (hρ : 0 < ρ') (h1 : r' ≤ r) (h2 : ρ' ≤ ρ) {f : IteratedPowerSeries K} (hf : T2 r ρ f) :
    T2 r' ρ' f ∧ g2 r' ρ' f ≤ g2 r ρ f := by
  have hle : ∀ q : ℕ × ℕ, ‖co f q.1 q.2‖ * r' ^ q.1 * ρ' ^ q.2 ≤ ‖co f q.1 q.2‖ * r ^ q.1 * ρ ^ q.2 := by
    intro q
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h1 _) (norm_nonneg _))
      (pow_le_pow_left₀ hρ.le h2 _) (pow_nonneg hρ.le _) (mul_nonneg (norm_nonneg _) (pow_nonneg (hr.le.trans h1) _))
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf (norm_planeCoeff_mul_pow_nonneg hr.le hρ.le f) hle, ?_⟩
  exact ciSup_le fun q => (hle q).trans (le_ciSup (T2_bdd hf) q)

theorem twoVarTate_planeEulerOperator_and_gaussNorm_le (hr : 0 < r) (hρ : 0 < ρ) {f : IteratedPowerSeries K} (hf : T2 r ρ f) : T2 r ρ (PlaneEulerOperator f) ∧ g2 r ρ (PlaneEulerOperator f) ≤ g2 r ρ f := by
  have hle : ∀ q : ℕ × ℕ, ‖co (PlaneEulerOperator f) q.1 q.2‖ * r ^ q.1 * ρ ^ q.2 ≤ ‖co f q.1 q.2‖ * r ^ q.1 * ρ ^ q.2 := by
    intro q
    rw [planeCoeff_planeEulerOperator, norm_mul]
    have := IsUltrametricDist.norm_natCast_le_one K q.1
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) this
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf (norm_planeCoeff_mul_pow_nonneg hr.le hρ.le _) hle, ?_⟩
  exact ciSup_le fun q => (hle q).trans (le_ciSup (T2_bdd hf) q)

theorem converges_restrictYZero_of_twoVarTate (hr : 0 < r) (hρ : 0 < ρ) {f : IteratedPowerSeries K} (hf : T2 r ρ f) : Conv r (restrictYZero f) := by
  have hinj : Function.Injective (fun n : ℕ => (n, 0)) := fun a b h => by simpa using h
  have := hf.comp hinj.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at this
  refine this.congr fun n => ?_
  simp [twoVarSeries_coeff_restrictYZero]

end Gauss
end
end AbsoluteGrothendieck.ConstantClassPlane
