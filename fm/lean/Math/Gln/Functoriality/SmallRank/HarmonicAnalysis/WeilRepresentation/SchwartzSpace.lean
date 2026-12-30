import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinDefs
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
open MeasureTheory Filter Topology Matrix SchwartzMap
open scoped ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.RealWeilRepresentation
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem jc [ProperSpace V] {P : Type} [TopologicalSpace P] (T : P → 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ))
    (h1 : ∀ p0 k m, ∃ q : 𝓢(V, ℂ) → ℝ, Continuous q ∧ q 0 = 0 ∧ ∀ᶠ p in 𝓝 p0, ∀ Φ, SchwartzMap.seminorm ℂ k m (T p Φ) ≤ q Φ)
    (h2 : ∀ Φ m, Continuous fun p : P × V => iteratedFDeriv ℝ m (T p.1 Φ) p.2) :
    Continuous fun p : P × 𝓢(V, ℂ) => T p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨p0, Φ0⟩ => ((schwartz_withSeminorms ℂ V ℂ).tendsto_nhds _ _).2 ?_
  rintro ⟨k, m⟩ ε hε
  obtain ⟨q, q1, q2, q3⟩ := h1 p0 k m
  obtain ⟨r, -, -, r3⟩ := h1 p0 (k + 1) m
  have a : ∀ᶠ Φ in 𝓝 Φ0, q (Φ - Φ0) < ε / 2 :=
    ((q1.comp (continuous_sub_right Φ0)).tendsto' Φ0 0 (by simp [q2])).eventually_lt_const (half_pos hε)
  set B := |r Φ0| + 1
  have B0 : 0 < B := by positivity
  have b : ∀ᶠ p in 𝓝 p0, ∀ x ∈ Metric.closedBall (0 : V) (8 * B / ε),
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (T p Φ0) x - iteratedFDeriv ℝ m (T p0 Φ0) x‖ < ε / 4 :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun x _ =>
      (((continuous_snd.norm.pow k).mul ((h2 Φ0 m).sub ((h2 Φ0 m).comp
        (continuous_const.prodMk continuous_snd))).norm).tendsto' (p0, x) 0 (by simp)).eventually_lt_const (by positivity)
  filter_upwards [prod_mem_nhds ((q3.and r3).and b) a] with ⟨p, Φ⟩ ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩
  have e : T p Φ - T p0 Φ0 = T p (Φ - Φ0) + (T p Φ0 - T p0 Φ0) := by rw [map_sub]; abel
  have s : SchwartzMap.seminorm ℂ k m (T p Φ0 - T p0 Φ0) ≤ ε / 4 := seminorm_le_bound ℂ k m _ (by positivity) fun x => by
    rw [show ⇑(T p Φ0 - T p0 Φ0) = ⇑(T p Φ0) - ⇑(T p0 Φ0) from rfl,
      iteratedFDeriv_sub_apply ((T p Φ0).smooth m).contDiffAt ((T p0 Φ0).smooth m).contDiffAt]
    by_cases hx : x ∈ Metric.closedBall (0 : V) (8 * B / ε)
    · exact (c3 x hx).le
    rw [mem_closedBall_zero_iff, not_le, div_lt_iff₀ hε] at hx
    have d1 := (le_seminorm ℂ (k + 1) m (T p Φ0) x).trans ((c2 Φ0).trans (le_abs_self _))
    have d2 := (le_seminorm ℂ (k + 1) m (T p0 Φ0) x).trans ((r3.self_of_nhds Φ0).trans (le_abs_self _))
    have x0 : 0 < ‖x‖ := (mul_pos_iff_of_pos_right hε).1 (by linarith)
    refine le_of_mul_le_mul_left ?_ x0
    have := mul_le_mul_of_nonneg_left (norm_sub_le (iteratedFDeriv ℝ m (T p Φ0) x) (iteratedFDeriv ℝ m (T p0 Φ0) x))
      (pow_nonneg x0.le (k + 1))
    rw [← mul_assoc, ← pow_succ']; simp only [B] at hx; linarith
  show SchwartzMap.seminorm ℂ k m (T p Φ - T p0 Φ0) < ε
  rw [e]
  have c4 : q (Φ - Φ0) < ε / 2 := c4
  linarith [map_add_le_add (SchwartzMap.seminorm ℂ k m) (T p (Φ - Φ0)) (T p Φ0 - T p0 Φ0), c1 (Φ - Φ0)]
theorem norm_iteratedFDeriv_complex_exp (i : ℕ) (z : ℂ) : ‖iteratedFDeriv ℝ i Complex.exp z‖ = ‖Complex.exp z‖ := by
  rw [← (Complex.contDiff_exp (𝕜 := ℂ) (n := i)).contDiffAt.restrictScalars_iteratedFDeriv (𝕜 := ℝ),
    Function.comp_apply, ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_eq_iterate, Complex.iter_deriv_exp]
theorem exp_bd {f : V → ℂ} (hf : f.HasTemperateGrowth) (m : ℕ) : ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x,
    ‖iteratedFDeriv ℝ m (Complex.exp ∘ f) x‖ ≤ C * (1 + ‖x‖) ^ k * ‖Complex.exp (f x)‖ := by
  obtain ⟨k, C, c0, h⟩ := hf.norm_iteratedFDeriv_le_uniform m
  refine ⟨k * m, m.factorial * (1 + C) ^ m, by positivity, fun x => ?_⟩
  have o : 1 ≤ (1 + ‖x‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg x])
  refine (norm_iteratedFDeriv_comp_le (Complex.contDiff_exp (𝕜 := ℝ)) hf.1 (by exact_mod_cast le_top) x
    (fun i _ => (norm_iteratedFDeriv_complex_exp i _).le) (D := (1 + C) * (1 + ‖x‖) ^ k) fun i h1 h2 => (h i h2 x).trans
      (le_trans (by gcongr; linarith) (le_self_pow₀ (by nlinarith) (by omega)))).trans_eq ?_
  rw [mul_pow, pow_mul]; ring
theorem hasTemperateGrowth_exp_mul_I₂ {f : V → ℝ} (hf : f.HasTemperateGrowth) : (fun x => Complex.exp (f x * Complex.I)).HasTemperateGrowth := by
  have t : (fun x => (f x : ℂ) * Complex.I).HasTemperateGrowth :=
    (Function.Complex.hasTemperateGrowth_ofReal.comp hf).mul (.const _)
  refine ⟨(Complex.contDiff_exp (𝕜 := ℝ)).comp t.1, fun m => ?_⟩
  obtain ⟨k, C, -, h⟩ := exp_bd t m
  exact ⟨k, C, fun x => by simpa [Function.comp_def] using h x⟩
theorem continuous_smulLeftCLM_prod [ProperSpace V] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {F : P × V → ℂ}
    (hF : F.HasTemperateGrowth) : Continuous fun p : P × 𝓢(V, ℂ) => smulLeftCLM ℂ (fun x => F (p.1, x)) p.2 := by
  have t : ∀ p, (fun x => F (p, x)).HasTemperateGrowth := fun p =>
    hF.comp (f := fun x => (p, x)) (by
      simpa [Pi.add_def] using (Function.HasTemperateGrowth.const (E := V) ((p, 0) : P × V)).add
        (ContinuousLinearMap.inr ℝ P V).hasTemperateGrowth)
  have d : ∀ {G : P × V → ℂ}, ContDiff ℝ ∞ G → ∀ (m : ℕ) p x, iteratedFDeriv ℝ m (fun x => G (p, x)) x =
      (iteratedFDeriv ℝ m G (p, x)).compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ P V := fun {G} hG m p x => by
    have := (ContinuousLinearMap.inr ℝ P V).iteratedFDeriv_comp_right (f := fun y => G (y + (p, 0)))
      (hG.comp (contDiff_id.add contDiff_const)) x (i := m) (by exact_mod_cast le_top)
    rw [iteratedFDeriv_comp_add_right] at this
    simpa [Function.comp_def] using this
  refine jc (fun p => (smulLeftCLM ℂ fun x => F (p, x)).toLinearMap) (fun p0 k m => ?_) fun Φ m => ?_
  · obtain ⟨l, C, c0, h⟩ := hF.norm_iteratedFDeriv_le_uniform m
    let S := (Finset.Iic (k + l, m)).sup (schwartzSeminormFamily ℂ V ℂ)
    refine ⟨fun Φ => ∑ i ∈ Finset.range (m + 1), m.choose i * (C * (2 + ‖p0‖) ^ l) * (2 ^ (k + l) * S Φ),
      continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_const.mul
        (Seminorm.continuous_finsetSup fun i _ => (schwartz_withSeminorms ℂ V ℂ).continuous_seminorm i)), by simp, ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds p0 one_pos] with p hp Φ
    refine seminorm_le_bound ℂ k m _ (by positivity) fun x => ?_
    have p1 : ‖p‖ ≤ ‖p0‖ + 1 := norm_le_norm_add_const_of_dist_le hp
    simp only [ContinuousLinearMap.coe_coe, smulLeftCLM_apply (t p), smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le (t p).1 (Φ.smooth ⊤) x (by exact_mod_cast le_top))
      (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have b1 : ‖iteratedFDeriv ℝ i (fun x => F (p, x)) x‖ ≤ C * (2 + ‖p0‖) ^ l * (1 + ‖x‖) ^ l := by
      rw [d hF.1]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_trans (mul_le_of_le_one_right
        (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_inr_le_one ..))
        ((h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) _).trans ?_))
      rw [mul_assoc, ← mul_pow]; gcongr
      have := norm_nonneg x; have := norm_nonneg p0
      rw [Prod.norm_def]; refine (add_le_add_right (max_le (b := ‖x‖) (c := ‖p0‖ + 1 + ‖x‖) (by linarith) (by linarith)) 1).trans ?_
      nlinarith
    have b2 := one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k + l, m)) (k := k + l) (n := m - i) le_rfl (by simp) Φ x
    calc _ ≤ (1 + ‖x‖) ^ k * (m.choose i * (C * (2 + ‖p0‖) ^ l * (1 + ‖x‖) ^ l) * ‖iteratedFDeriv ℝ (m - i) Φ x‖) := by
          gcongr; linarith
      _ = m.choose i * (C * (2 + ‖p0‖) ^ l) * ((1 + ‖x‖) ^ (k + l) * ‖iteratedFDeriv ℝ (m - i) Φ x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b2 (by positivity)
  · have c : ContDiff ℝ ∞ fun y : P × V => F y * Φ y.2 := hF.1.mul ((Φ.smooth ⊤).comp contDiff_snd)
    simp only [ContinuousLinearMap.coe_coe, smulLeftCLM_apply (t _), smul_eq_mul, d c]
    exact (ContinuousMultilinearMap.compContinuousLinearMapL _).continuous.comp
      (c.continuous_iteratedFDeriv (by exact_mod_cast le_top))
theorem continuous_compCLM_prod [ProperSpace V] {P : Type} [TopologicalSpace P] {L : P → V ≃L[ℝ] V}
    (c1 : Continuous fun p => (L p : V →L[ℝ] V)) (c2 : Continuous fun p => ((L p).symm : V →L[ℝ] V)) :
    Continuous fun p : P × 𝓢(V, ℂ) => compCLMOfContinuousLinearEquiv ℂ (L p.1) p.2 := by
  have d : ∀ (Φ : 𝓢(V, ℂ)) (m : ℕ) p x, iteratedFDeriv ℝ m (compCLMOfContinuousLinearEquiv ℂ (L p) Φ) x =
      (iteratedFDeriv ℝ m Φ (L p x)).compContinuousLinearMap fun _ => (L p : V →L[ℝ] V) := fun Φ m p x =>
    (L p : V →L[ℝ] V).iteratedFDeriv_comp_right (Φ.smooth ⊤) x (by exact_mod_cast le_top)
  refine jc (fun p => (compCLMOfContinuousLinearEquiv ℂ (L p)).toLinearMap) (fun p0 k m => ?_) fun Φ m => ?_
  · set A := ‖(L p0 : V →L[ℝ] V)‖ + 1
    set B := ‖((L p0).symm : V →L[ℝ] V)‖ + 1
    refine ⟨fun Φ => B ^ k * A ^ m * SchwartzMap.seminorm ℂ k m Φ,
      continuous_const.mul ((schwartz_withSeminorms ℂ V ℂ).continuous_seminorm (k, m)), by simp, ?_⟩
    filter_upwards [c1.norm.continuousAt.eventually_le_const (lt_add_one _),
      c2.norm.continuousAt.eventually_le_const (lt_add_one _)] with p a b Φ
    refine seminorm_le_bound ℂ k m _ (by positivity) fun x => ?_
    have x1 : ‖x‖ ≤ B * ‖L p x‖ := by
      have := ((L p).symm : V →L[ℝ] V).le_opNorm (L p x)
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at this
      exact this.trans (by gcongr)
    simp only [ContinuousLinearMap.coe_coe, d]
    have := ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ m Φ (L p x))
      fun _ => (L p : V →L[ℝ] V)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    calc _ ≤ (B * ‖L p x‖) ^ k * (‖iteratedFDeriv ℝ m Φ (L p x)‖ * A ^ m) := by gcongr; exact this.trans (by gcongr)
      _ = B ^ k * A ^ m * (‖L p x‖ ^ k * ‖iteratedFDeriv ℝ m Φ (L p x)‖) := by ring
      _ ≤ _ := by gcongr; exact le_seminorm ℂ k m Φ _
  · simp only [ContinuousLinearMap.coe_coe, d]
    have := ((Φ.smooth ⊤).continuous_iteratedFDeriv (m := m) (by exact_mod_cast le_top)).comp
      ((c1.comp continuous_fst).clm_apply continuous_snd)
    exact ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ (fun _ : Fin m => V) (fun _ => V)
      ℂ).cont.comp (continuous_pi fun _ => c1.comp continuous_fst)).clm_apply this
variable {n : ℕ}
theorem hasTemperateGrowth_apply (i : Fin n) : (fun x : Fin n → ℝ => x i).HasTemperateGrowth :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasTemperateGrowth
def gauss (n : ℕ) {c : ℝ} (hc : 0 < c) : 𝓢(Fin n → ℝ, ℂ) :=
  have t : (fun x : Fin n → ℝ => ((-c * ∑ i, x i * x i : ℝ) : ℂ)).HasTemperateGrowth :=
    Function.Complex.hasTemperateGrowth_ofReal.comp (((Function.HasTemperateGrowth.const _).mul
      (by simpa [Finset.sum_fn] using Function.HasTemperateGrowth.sum (s := Finset.univ) fun i _ => (hasTemperateGrowth_apply i).mul (hasTemperateGrowth_apply i))))
  { toFun := fun x => Complex.exp (-c * ∑ i, x i * x i : ℝ)
    smooth' := (Complex.contDiff_exp (𝕜 := ℝ)).comp t.1
    decay' := fun k m => by
      obtain ⟨l, C, c0, h⟩ := exp_bd t m
      refine ⟨C * ((k + l).factorial * Real.exp c / c ^ (k + l)) * Real.exp c, fun x => ?_⟩
      have x0 := norm_nonneg x
      have s : ‖x‖ * ‖x‖ ≤ ∑ i, x i * x i := by
        rw [← Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))]
        refine mul_self_le_mul_self x0 ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.abs_le_sqrt ?_)
        rw [sq]; exact Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
      have p := Real.pow_div_factorial_le_exp (c * (1 + ‖x‖)) (by positivity) (k + l)
      rw [mul_pow, div_le_iff₀ (by positivity)] at p
      have e : Real.exp (c * (1 + ‖x‖)) * Real.exp (-c * ∑ i, x i * x i) ≤ Real.exp c * Real.exp c := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; nlinarith [mul_nonneg hc.le (sq_nonneg (‖x‖ - 1)), mul_nonneg hc.le x0]
      calc _ ≤ (1 + ‖x‖) ^ k * (C * (1 + ‖x‖) ^ l * Real.exp (-c * ∑ i, x i * x i)) := by
            have := h x
            rw [Complex.norm_exp_ofReal] at this
            gcongr; · linarith
            · exact this
        _ = C * (c ^ (k + l) * (1 + ‖x‖) ^ (k + l) * Real.exp (-c * ∑ i, x i * x i)) / c ^ (k + l) := by
            rw [pow_add (1 + ‖x‖)]; field_simp
        _ ≤ C * (Real.exp (c * (1 + ‖x‖)) * (k + l).factorial * Real.exp (-c * ∑ i, x i * x i)) / c ^ (k + l) := by gcongr
        _ = C * ((k + l).factorial * (Real.exp (c * (1 + ‖x‖)) * Real.exp (-c * ∑ i, x i * x i))) / c ^ (k + l) := by ring
        _ ≤ C * ((k + l).factorial * (Real.exp c * Real.exp c)) / c ^ (k + l) := by gcongr
        _ = _ := by ring }
theorem gauss_apply {c : ℝ} (hc : 0 < c) (x) : gauss n hc x = Complex.exp (-c * ∑ i, x i * x i : ℝ) := rfl
end LocalHarmonicAnalysis.RealWeilRepresentation
