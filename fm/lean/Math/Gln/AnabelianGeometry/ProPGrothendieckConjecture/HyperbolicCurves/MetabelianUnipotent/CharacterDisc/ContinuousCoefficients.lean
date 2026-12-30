import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CommutatorTraces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.InnerElements

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix
section
variable {R V : Type} [CommRing R] [IsDomain R] [AddCommGroup V] [Module R V] {r : ℕ}
structure t7F (T : V →ₗ[R] V) (Z : Submodule R V) (d : V) (P : V →ₗ[R] Fin r → R) (L : (Fin r → R) →ₗ[R] V) (D : R) : Prop where
  ne : D ≠ 0
  dz : d ∈ Z
  lz : ∀ w, L w ∈ Z
  pd : P d = 0
  pl : ∀ w, P (L w) = D • w
  lp : ∀ c ∈ Z, ∃ b : R, D • c = L (P c) + b • d
  tz : ∀ c ∈ Z, T c ∈ Z
  td : T d = d
theorem t7_alg {T β : V →ₗ[R] V} {Z Z' d d'} {P P' : V →ₗ[R] Fin r → R} {L L' D D'} (F : t7F T Z d P L D) (F' : t7F T Z' d' P' L' D') (bz : ∀ c ∈ Z, β c ∈ Z') (bd : β d = d')
    (bi : ∀ c ∈ Z, β c = 0 → c = 0) (bt : ∀ c ∈ Z, ∃ b : R, β (T c) = T (β c) + b • d') :
    (LinearMap.toMatrix' (P ∘ₗ T ∘ₗ L)).trace * D' = (LinearMap.toMatrix' (P' ∘ₗ T ∘ₗ L')).trace * D := by
  have B0 : (LinearMap.toMatrix' (P' ∘ₗ β ∘ₗ L)).det ≠ 0 := fun o => by
    obtain ⟨w, w0, o⟩ := Matrix.exists_mulVec_eq_zero_iff.2 o
    rw [LinearMap.toMatrix'_mulVec] at o
    obtain ⟨b, e⟩ := F'.lp _ (bz _ (F.lz w))
    rw [show P' (β (L w)) = 0 from o, map_zero, zero_add] at e
    have := congrArg P (bi (D' • L w - b • d) (sub_mem (Z.smul_mem _ (F.lz w)) (Z.smul_mem _ F.dz)) (by rw [map_sub, map_smul, map_smul, e, bd, sub_self]))
    simp [F.pl, F.pd, F.ne, F'.ne, w0] at this
  have e : D' • ((P' ∘ₗ β ∘ₗ L) ∘ₗ (P ∘ₗ T ∘ₗ L)) = D • ((P' ∘ₗ T ∘ₗ L') ∘ₗ (P' ∘ₗ β ∘ₗ L)) := LinearMap.ext fun w => by
    obtain ⟨a, e⟩ := F.lp _ (F.tz _ (F.lz w))
    obtain ⟨b, f⟩ := F'.lp _ (bz _ (F.lz w))
    obtain ⟨c, g⟩ := bt _ (F.lz w)
    simp only [LinearMap.smul_apply, LinearMap.comp_apply]
    rw [← sub_eq_iff_eq_add.2 e, ← sub_eq_iff_eq_add.2 f]
    simp only [map_sub, map_smul, map_add, g, bd, F'.td, F'.pd, smul_zero, sub_zero, add_zero]
    exact smul_comm _ _ _
  replace e := congrArg LinearMap.toMatrix' e
  rw [map_smul, map_smul, LinearMap.toMatrix'_comp (P' ∘ₗ β ∘ₗ L), LinearMap.toMatrix'_comp (P' ∘ₗ T ∘ₗ L')] at e
  generalize LinearMap.toMatrix' (P' ∘ₗ β ∘ₗ L) = B at B0 e
  replace e := congrArg (fun M => (B.adjugate * M).trace) e
  simp only [Matrix.mul_smul, Matrix.trace_smul] at e
  rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.trace_mul_comm B.adjugate, Matrix.mul_assoc, Matrix.mul_adjugate] at e
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul] at e
  exact mul_left_cancel₀ B0 (by linear_combination e)
end
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [TopologicalSpace Q]
theorem t7_sh (f : ℂ_[p]⟦X⟧) : f = X * (PowerSeries.mk fun k => coeff (k + 1) f) + C (coeff 0 f) := by
  simpa using eq_X_mul_shift_add_const f
theorem t7_cont {ρ : ℝ} (r0 : 0 < ρ) (k : ℕ) : ∀ (M : ℝ) (f : Q → ℂ_[p]⟦X⟧), (∀ a, Bd ρ M (f a)) → (∀ z, z ≠ 0 → ‖z‖ < ρ → Continuous fun a => sv (f a) z) → Continuous fun a => coeff k (f a) := by
  have s : ∀ (M : ℝ) (f : ℂ_[p]⟦X⟧), Bd ρ M f → Bd ρ (M / ρ) (PowerSeries.mk fun k => coeff (k + 1) f) ∧ ∀ z, ‖z‖ < ρ → sv f z = z * sv (PowerSeries.mk fun k => coeff (k + 1) f) z + coeff 0 f := fun M f b => by
    refine ⟨fun k => ?_, fun z o => ?_⟩
    · rw [coeff_mk, le_div_iff₀ r0, mul_assoc, ← pow_succ]; exact b _
    · rw [sv, (mp_summable b o).tsum_eq_zero_add, sv, ← tsum_mul_left, add_comm]
      simp only [coeff_mk, pow_zero, mul_one, add_left_inj]
      exact tsum_congr fun k => by ring
  have z0 : ∀ (M : ℝ) (f : Q → ℂ_[p]⟦X⟧), (∀ a, Bd ρ M (f a)) → (∀ z, z ≠ 0 → ‖z‖ < ρ → Continuous fun a => sv (f a) z) → Continuous fun a => coeff 0 (f a) := fun M f b c => by
    refine continuous_of_uniform_approx_of_continuous fun u m => ?_
    obtain ⟨ε, e0, e1⟩ := Metric.mem_uniformity_dist.1 m
    have n : 0 < |M / ρ| + 1 := by positivity
    obtain ⟨z, z0, z1⟩ := NormedField.exists_norm_lt ℂ_[p] (lt_min r0 (div_pos e0 n))
    obtain ⟨z1, z2⟩ := lt_min_iff.1 z1
    refine ⟨_, c z (norm_pos_iff.1 z0) z1, fun a => e1 ?_⟩
    rw [dist_comm, dist_eq_norm, (s M _ (b a)).2 z z1, add_sub_cancel_right, norm_mul]
    refine (mul_le_mul_of_nonneg_left ((mp_le (s M _ (b a)).1 z1.le).trans ((le_abs_self _).trans (lt_add_one _).le)) z0.le).trans_lt ((lt_div_iff₀ n).1 z2)
  induction k with
  | zero => exact z0
  | succ k ih =>
    intro M f b c
    simpa only [coeff_mk] using ih _ _ (fun a => (s M _ (b a)).1) fun z n o => (((c z n o).sub (z0 M f b c)).div_const z).congr fun a => by
      rw [Pi.sub_apply, (s M _ (b a)).2 z o]; field_simp; ring
end
end ProPGrothendieck.HyperbolicCurves
