import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RationalPlane.KernelSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.PowerSeries.TopologicalNilpotence

noncomputable section
namespace ProPGrothendieck.SO.A.U
open PowerSeries ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.P
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg)
open scoped MvPowerSeries.WithPiTopology
theorem mem_range_iff_coeff_mem_subalgebra {k : Type} [Field k] {A : Subalgebra k k⟦X⟧} {f : PolynomialPowerSeries k⟦X⟧} : f ∈ (mp A.val.toRingHom).range ↔ ∀ j n, (coeff j f).coeff n ∈ A := ⟨by rintro ⟨g, rfl⟩ j n; simp [mp], fun h => by
  choose g e using fun j => (Polynomial.lifts_iff_coeff_lifts (f := A.val.toRingHom) _).2 fun n => ⟨⟨_, h j n⟩, rfl⟩
  exact ⟨mk g, PowerSeries.ext fun j => by simpa [mp] using e j⟩⟩
set_option maxHeartbeats 500000 in
theorem exists_transcendental_derivative_stable_subalgebra (tr : LogTranscendentalOverBounded) : P.ForallWeightPlanes fun p _ _ _ _ _ _ _ _ _ U x a => (∀ y, x y ∈ (algebraMap ℚ_[p] ℂ_[p]).range) → ∀ t ∈ FiniteOrderCharacters₂ p U, ∀ h (z : _ → U) (χ : _ →* SurfacePowerSeriesRing p h) (ev : SurfacePowerSeriesRing p h →+* PolynomialPowerSeries ℂ_[p]⟦X⟧), IsUniversalSurfaceCharacter z χ → Continuous ev → (∀ y, ev (χ y) = PlaneCharacter x a t y) →
    ∃ A : Subalgebra ℂ_[p] ℂ_[p]⟦X⟧, Transcendental A (X : ℂ_[p]⟦X⟧) ∧ (∀ f ∈ A, derivative (R := _) f ∈ A) ∧ (∀ f, IsAlgebraic A f → f ∈ A) ∧ (∀ f j n, (coeff j (ev f)).coeff n ∈ A) ∧
      (∃ m, ∀ c : Fin m → U → _, (∀ i, c i ∈ PlaneCocycles (PlaneCharacter x a t) ∧ ∀ y j n, (coeff j (c i y)).coeff n ∈ A) → ∃ f : Fin m → PolynomialPowerSeries A, f ≠ 0 ∧ ∑ i, mp A.val.toRingHom (f i) • c i = 0) ∧
      ∀ (T : Set (U →₀ ℤ)), ∀ c ∈ PlaneCocycles (PlaneCharacter x a t), (∀ ν : T, Finsupp.linearCombination ℤ c ν = 0) → ∃ f : PolynomialPowerSeries ℂ_[p]⟦X⟧, constantCoeff f ≠ 0 ∧
        f • c ∈ Submodule.span (PolynomialPowerSeries ℂ_[p]⟦X⟧) {c | c ∈ PlaneCocycles (PlaneCharacter x a t) ∧ (∀ ν : T, Finsupp.linearCombination ℤ c ν = 0) ∧ ∀ y j n, (coeff j (c y)).coeff n ∈ A} := by
  rintro p hp Q _ _ _ _ _ _ g a' b' G₀ p2 hQ - - - E _ _ _ _ κ - - θ d U - - α β x a - ⟨hx, x0, -, -, -, ha⟩ xq t ht h z χ ev v ce e
  have ub := ub_of_uv hQ v
  obtain ⟨M, hM⟩ := (isCompact_range hx.1).isBounded.exists_norm_le
  obtain ⟨r, r0, hr⟩ := NormedField.exists_norm_lt ℚ_[p] (inv_pos.2 (lt_max_of_lt_right one_pos : 0 < max M 1))
  obtain ⟨s, es⟩ : ∃ s, s = algebraMap ℚ_[p] ℂ_[p] r := ⟨_, rfl⟩
  have s0 : s ≠ 0 := es ▸ (map_ne_zero _).2 (norm_pos_iff.1 r0)
  let ρ : ℂ_[p]⟦X⟧ →ₐ[ℂ_[p]] ℂ_[p]⟦X⟧ := ⟨rescale s, fun c => PowerSeries.ext fun n => by rcases n with _ | n <;> simp [coeff_C]⟩
  have cρ : ∀ f i n j, cf i n j (mp ρ.toRingHom f) = s ^ i * cf i n j f := fun f i n j => by simp [cf, mp, ρ]
  obtain ⟨A, le, t1, t2, t3⟩ := powerSeriesSubalgebra_A (A := (substExpSubalgebra p).comap ρ) (fun o => tr p (by
    have := (o.ringHom_of_comp_eq (ρ.toRingHom.restrict _ (substExpSubalgebra p) fun _ m => m) ρ.toRingHom (fun u w q => Subtype.ext (rescale_injective s0 (congrArg Subtype.val q))) rfl).smul (algebraMap _ (substExpSubalgebra p) s⁻¹)
    rwa [algebraMap_smul, show s⁻¹ • ρ.toRingHom X = X by simp [ρ, ← smul_eq_C_mul, s0]] at this)) fun f m => by
    rw [Subalgebra.mem_comap, show ρ (derivative (R := _) f) = s⁻¹ • derivative (R := _) (ρ f) from PowerSeries.ext fun n => by simp [ρ, coeff_derivative]; field_simp; ring]
    exact (substExpSubalgebra p).smul_mem (derivative_of_mem_substExpSubalgebra m) _
  have b : ∀ f j n, (coeff j (ev f)).coeff n ∈ A := fun f j n => le (by
    simpa [mp] using mem_range_map_substExpSubalgebra_iff.1 (mem_range_map_substExpSubalgebra_of_continuous ub (x := s • x) (fun y => by
      obtain ⟨w, q⟩ := xq y
      refine ⟨⟨r * w, ?_⟩, (map_mul (algebraMap ℚ_[p] ℂ_[p]) r w).trans (by rw [q, ← es]; rfl)⟩
      rw [norm_mul, ← norm_algebraMap' ℂ_[p] w, q]
      exact (mul_le_mul hr.le ((hM _ ⟨y, rfl⟩).trans (le_max_left M 1)) (norm_nonneg _) (by positivity)).trans inv_mul_le_one) (fun n => (ha n _ rfl).1) ht (ev := (mp ρ.toRingHom).comp ev)
      (continuous_iff_continuous_cf.2 fun i n j => ((continuous_iff_continuous_cf.1 ce i n j).const_mul _).congr fun f => (cρ _ i n j).symm) (fun y => polynomialPowerSeries_coeff_ext fun i n j => by rw [RingHom.comp_apply, cρ, e, cf_Ex_eq, cf_Ex_eq, Pi.smul_apply, smul_eq_mul]; ring) f) j n)
  obtain ⟨i, x0⟩ := l2_x ub hx x0
  obtain ⟨u, -, c2⟩ := l2_u p2 hQ v i
  obtain ⟨c1, c2⟩ := c2 ev _ ce e
  have d0 : constantCoeff (PlaneCharacter x a t (z i) - 1) ≠ 0 := l2_c t (z i) ▸ Polynomial.C_ne_zero.2 (x0 t)
  refine ⟨A, t1, t2, t3, b, ⟨h + h + 1, fun c m => ?_⟩, fun T c m o => ?_⟩
  · choose w hw using fun j e => mem_range_iff_coeff_mem_subalgebra.2 ((m j).2 (z e))
    obtain ⟨f, q, j, o⟩ := Fintype.not_linearIndependent_iff.1 fun l : LinearIndependent (PolynomialPowerSeries A) w => by simpa using l.fintype_card_le_finrank
    refine ⟨f, Function.ne_iff.2 ⟨j, o⟩, (smul_eq_zero.1 ((c2 _ (sum_mem fun j _ => Submodule.smul_mem _ _ (m j).1)).symm.trans (Finset.sum_eq_zero fun e _ => smul_eq_zero_of_left ?_ _))).resolve_left fun o => d0 (by rw [o, map_zero])⟩
    simpa [← hw] using congrArg (mp A.val.toRingHom) (congrFun q e)
  have lc : ∀ (y : _ → PolynomialPowerSeries ℂ_[p]⟦X⟧) ν, Finsupp.linearCombination ℤ (∑ e, y e • ev ∘ u e) ν = ∑ e, ev (Finsupp.linearCombination ℤ (u e) ν) * y e := fun y ν => by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Finset.smul_sum, map_sum, Finset.sum_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [map_zsmul, smul_mul_assoc, mul_comm]; rfl)
  choose ω hω using fun (ν : T) e => mem_range_iff_coeff_mem_subalgebra.2 (b (Finsupp.linearCombination ℤ (u e) ν))
  obtain ⟨f, f0, k⟩ := ker_le_span_of_integral_relations (j := Polynomial.mapRingHom A.val.toRingHom) (Polynomial.map_injective _ Subtype.val_injective) .univ ω (c ∘ z) (by simp) fun ν => by
    refine (Finset.sum_congr rfl fun e _ => congrArg (· * _) (hω ν e)).trans ((lc _ _).symm.trans ((congrArg (Finsupp.linearCombination ℤ · ν.1) (c2 c m)).trans ?_))
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm] using congrArg ((PlaneCharacter x a t (z i) - 1) * ·) (o ν)
  refine ⟨f * _, by rw [map_mul]; exact mul_ne_zero f0 d0, ?_⟩
  rw [mul_smul, ← c2 c m]
  refine Submodule.span_mono ?_ (map_smul (Fintype.linearCombination _ fun e => ev ∘ u e) f (c ∘ z) ▸ Submodule.apply_mem_span_image_of_mem_span _ k :)
  rintro _ ⟨_, ⟨w, ⟨-, q⟩, rfl⟩, rfl⟩
  rw [Fintype.linearCombination_apply]
  refine ⟨sum_mem fun e _ => Submodule.smul_mem _ _ (c1 e), fun ν => (lc _ _).trans (by simpa [← hω, mp] using congrArg (mp A.val.toRingHom) (q ν)), fun y => mem_range_iff_coeff_mem_subalgebra.1 ?_⟩
  rw [Finset.sum_apply]
  exact sum_mem fun e _ => mul_mem ⟨w e, rfl⟩ (mem_range_iff_coeff_mem_subalgebra.2 (b _))
end ProPGrothendieck.SO.A.U
