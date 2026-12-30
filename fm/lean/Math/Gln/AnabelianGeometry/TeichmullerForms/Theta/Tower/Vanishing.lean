import Gln.AnabelianGeometry.TeichmullerForms.Theta.Tower.Evaluations
import Gln.AnabelianGeometry.TeichmullerForms.Theta.CuspForms.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Tower
open Filter Half MeasureTheory Nil Real Set Siegel Submodule Topology Transfer
open scoped Pointwise

theorem exists_small_eq_zero {h h' : Place → ℝ} (hi : Integrable h) (hi' : Integrable h') : ∃ ε > 0, ∀ a : Qbar,
    (∀ᵐ w : Place, w.1 ≠ none → w.abs a ≤ exp (h w)) →
    (∀ᵐ w : Place, w.1 = none → w.abs a ≤ exp (h' w) * ε) → a = 0 := by
  have hS := Place.measurableSet_above none
  have hv := Place.volume_above none
  let c := -1 - ∫ w, (h ⊔ h') w
  have hc : Integrable ({w : Place | w.1 = none}.indicator fun _ => c) :=
    (integrableOn_const (hv.trans_ne ENNReal.one_ne_top)).integrable_indicator hS
  refine ⟨exp c, exp_pos c, fun a H H' => by_contra fun ha => ?_⟩
  have := integral_mono_ae (Place.integrable_log_abs a) ((hi.sup hi').add hc) (by
    filter_upwards [H, H'] with w H H'
    rw [log_le_iff_le_exp (w.abs.pos ha)]
    by_cases hw : w.1 = none
    · exact (H' hw).trans (by simp [hw, ← exp_add])
    · exact (H hw).trans (by simp [hw]))
  rw [Place.integral_log_abs, integral_add' (hi.sup hi') hc, integral_indicator_const _ hS, Measure.real, hv] at this
  norm_num [c] at this

theorem abs_le_one_of_isIntegral {v : AbsoluteValue Qbar ℝ} (hv : IsNonarchimedean v) {a : Qbar}
    (ha : IsIntegral ℤ a) : v a ≤ 1 := by
  let _ := v.toNormedField
  have : IsUltrametricDist Qbar := .isUltrametricDist_of_isNonarchimedean_norm hv
  exact (Valuation.integer.integers (NormedField.valuation (K := Qbar))).isIntegral_iff_v_le_one.1 ha.tower_top

variable {p : ℕ} [Fact p.Prime] {F I V : Type} [Field F] [Algebra Qbar F] {A : PeriodMap p F} {j l m n : ℕ}
  {L : F →ₗ[Qbar] Qbar}

theorem dominated_aeval {v : AbsoluteValue Qbar ℝ} (hv : IsNonarchimedean v) {c : ℝ} {θ : V → F} (hc : 0 ≤ c)
    (h : ∀ y, Dominated v A.t c (θ y)) {P : MvPolynomial V Qbar} (hP : P.IsHomogeneous j)
    (hi : ∀ e, IsIntegral ℤ (P.coeff e)) : Dominated v (A.t ^ j) (c ^ j) (P.aeval θ) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine .sum_of_isNonarchimedean hv (A.isLinearSystem.pow j).nonempty (by positivity) _ fun e he => ?_
  have := (Dominated.prod e.support fun y _ => (h y).pow (e y)).smul (P.coeff e)
  simp only [Finset.prod_pow_eq_pow_sum, ← hP.degree_eq_sum_deg_support he, Algebra.smul_def] at this
  exact this.mono (mul_le_of_le_one_left (by positivity) (abs_le_one_of_isIntegral hv (hi e)))

variable (A) in
theorem aeval_mem_forms {P : MvPolynomial _ Qbar} (hP : P.IsHomogeneous j) : P.aeval A.θ ∈ forms A j := by
  have := mem_map_of_mem (f := (MvPolynomial.aeval A.θ).toLinearMap)
    ((MvPolynomial.homogeneousSubmodule_one_pow Qbar j).ge hP)
  rw [Submodule.map_pow, MvPolynomial.homogeneousSubmodule_one_eq_span_X, map_span, ← range_comp] at this
  exact pow_le_forms A j (by simpa [Function.comp_def] using this)

variable (A) in
theorem exists_moment_eq_zero : ∃ k, ∀ᶠ n in atTop, ∀ (X : Type) (g : X → F) j, AreBounded A j g →
    ∀ L ∈ finiteHeight A (j + (k + 8 * n)), ∀ u, ‖u‖ = 1 → ∃ (e : ℕ) (S : Set F), S ⊆ forms A k ∧
      (∀ (z : Point F) s, z.InChart A.t s → ∃ P ∈ S, z (P / s ^ k) ≠ 0) ∧ ∀ x, ∀ P ∈ S, ∀ y,
        L (g x * P * tensorPower n (slice u (weilUnit p ^ e) (half A.θ)) y) =
          factor p (Fin A.genus) ^ (e * n) * thetaMoment A L (g x * P) n y → thetaMoment A L (g x * P) n y = 0 := by
  obtain ⟨k, hk⟩ := Cusp.exists_cuspForms p (Fin A.genus) A.ψ
  refine ⟨k, hk.mono fun n hn X g j hg L hL u hu => ?_⟩
  obtain ⟨h, hi, H⟩ := hg.exists_bound hL
  obtain ⟨-, h₁, hi₁, H₁⟩ := areBounded_θ A
  obtain ⟨hΘ, h₂, hi₂, H₂⟩ := (areBounded_half A).tensorPower n
  obtain ⟨B, -, hB⟩ := Sections.exists_dominated_θ A
  obtain ⟨ε, hε, small⟩ := exists_small_eq_zero (hi.add ((hi₁.const_mul k).add hi₂)) hi
  obtain ⟨e, S, hS, hσ⟩ := hn u hu B ε hε
  replace hσ := fun σ (z : Point F) s hz => hσ σ (σ ∘ thetaNull A z s) ((A.isThetaNull z s hz).2 σ)
  simp only [← MvPolynomial.eval₂_comp] at hσ
  refine ⟨e, MvPolynomial.aeval A.θ '' S, forall_mem_image.2 fun P hP => aeval_mem_forms A (hS P hP).1,
    fun z s hz => ?_, fun x => forall_mem_image.2 fun P hP y hy => ?_⟩
  · obtain ⟨y, hy⟩ := A.subset_range hz.1
    obtain ⟨P, hP, h⟩ := (hσ (Embedding.hom 1) z s hz).1
      (Function.ne_iff.2 ⟨y, by simp [thetaNull, hy, A.isLinearSystem.ne_zero hz.1]⟩)
    exact ⟨_, ⟨P, hP, rfl⟩, (HasValue.aeval (hasValue_θ hz) (hS P hP).1).2.trans_ne ((map_ne_zero _).1 h)⟩
  have hmem := mem_of_mem_sections (aeval_mem_forms A (hS P hP).1)
  refine small _ (H.mono fun w H hw => ?_) (H.mono fun w H hw => ?_)
  · have := (dominated_aeval (Place.isNonarchimedean hw) (exp_nonneg _) (pow_one A.t ▸ H₁ w) (hS P hP).1
      (hS P hP).2).mul (H₂ w y)
    rw [← pow_add] at this
    simpa [thetaMoment, mul_assoc, exp_add, exp_nat_mul] using H x _ (mul_mem hmem (hΘ y)) _ this
  obtain ⟨σ, hw'⟩ := Place.exists_complex hw
  have := H x (P.aeval A.θ * tensorPower n (slice u (weilUnit p ^ e) (half A.θ)) y)
    (mul_mem hmem (prod_mem fun _ _ => sum_mem fun _ _ => (areBounded_half A).1 _))
    (ε * factor p (Fin A.genus) ^ (e * n)) (dominated_of_hasValue fun z s hz hs =>
    ⟨_, (HasValue.aeval (hasValue_θ hz) (hS P hP).1).mul (.tensorPower (a := slice u (weilUnit p ^ e)
      (half (thetaNull A z s))) (fun _ => .sum fun _ _ => hasValue_half hz _) y), by
      rw [hw']
      simpa only [map_mul, tensorPower, map_prod, map_slice, map_half, Function.comp_def] using
        (hσ σ z s hz).2 (fun y => (hw' _).ge.trans
          ((dominated_iff A.isLinearSystem).1 ((hB y _).2 (abs_natCast_of_none hw)) z s hz hs).2) P hP y⟩)
  rw [← mul_assoc, hy, map_mul, map_pow, abs_natCast_of_none hw, ← mul_assoc, mul_comm] at this
  exact le_of_mul_le_mul_right this (pow_pos (Nat.cast_pos.2 (pow_pos (modulus_pos _) _)) _)

theorem ae_tendsto_thetaMoment (hC : Continuity p (Fin A.genus)) (hn : 0 < n) {f : I → F}
    (hf : ∀ i, f i ∈ forms A l) (hL : L ∈ finiteHeight A (l + 8 * (m + n)))
    (h0 : ∀ i, thetaMoment A L (f i) (m + n) =ᶠ[conull _] 0) {g : F}
    (hg : g ∈ span Qbar (range fun x : I × _ => f x.1 * tensorPower m (half A.θ) x.2)) :
    ∀ᵐ σ : Embedding, Tendsto (fun y => σ (thetaMoment A L g n y)) (conull _) (𝓝 0) := by
  induction hg using span_induction with
  | zero => simp [thetaMoment]
  | add _ _ _ _ h h' => exact (h.and h').mono fun σ h => by simpa [thetaMoment, add_mul] using h.1.add h.2
  | smul a _ _ h => exact h.mono fun σ h => by simpa [thetaMoment] using h.const_mul (σ a)
  | mem _ h =>
    obtain ⟨⟨i, x⟩, rfl⟩ := h
    filter_upwards [ae_mem_powerMixtures hC hL (hf i)] with σ h
    simpa [thetaMoment, tensorPower_append, mul_assoc] using
      tendsto_slice h (tendsto_const_nhds.congr' ((h0 i).mono fun y hy => by simp [hy])) hn x

theorem Generates.eventually_eq_zero [Finite I] {f : I → F} (hf : Generates A l f)
    (hC : Continuity p (Fin A.genus)) (hD : A.Division) : ∀ᶠ N in atTop, ∀ L ∈ finiteHeight A (l + 8 * N),
      (∀ i, thetaMoment A L (f i) N =ᶠ[conull _] 0) → forms A (l + 8 * N) ≤ L.ker := by
  obtain ⟨k, hk⟩ := exists_moment_eq_zero A
  obtain ⟨n, key, hn⟩ := (hk.and (eventually_gt_atTop 0)).exists
  obtain ⟨j₀, hj⟩ := eventually_atTop.1 (hf.le.and (eventually_weight (hD k) (w := (l + ·)) (by simp)))
  refine hf.le_half.mp ?_
  rw [← map_add_atTop_eq_nat n, eventually_map]
  filter_upwards [hf.le_half, eventually_ge_atTop (k + j₀)] with m hm hkm hN L hL h0
  obtain ⟨j, hkj⟩ := Nat.exists_eq_add_of_le (show k ≤ 8 * m by omega)
  obtain ⟨hj, hD⟩ := hj j (by omega)
  refine hN.trans (span_le.2 (range_subset_iff.2 fun ⟨i, y⟩ => by_contra fun hy => ?_))
  obtain ⟨⟨x, y⟩, rfl⟩ := (Fin.appendEquiv m n).surjective y
  have hL' : L ∈ finiteHeight A (l + 8 * m + 8 * n) := by rwa [add_assoc, ← mul_add]
  have hM (g : forms A (l + 8 * m)) := isMoment_thetaMoment hC hL' g.2
  obtain ⟨ι, ψ, hι⟩ := exists_generic A
  obtain ⟨u, M₀, hu, hM₀, H⟩ := exists_slices ι ι.injective hι ⟨0, hn⟩
    ((LinearMap.mul Qbar F).compr₂ L ∘ₗ (forms A (l + 8 * m)).subtype)
    (fun g s => (IsMoment.sum fun a _ => (hM g).translate a).isMixtureSupport)
    (fun g Z => exists_single_notMem (hM g).height
      ((ae_mem_powerMixtures hC hL' g.2).and (ae_tendsto_thetaMoment hC hn hf.mem hL h0 (hm g.2))) _)
    ⟨⟨_, forms_mul_le A _ _ (mul_mem_mul (hf.mem i) (((areBounded_half A).tensorPower m).mem x))⟩, y, by
      simpa [Fin.appendEquiv, tensorPower_append, mul_assoc] using hy⟩
  have hg := ((AreBounded.of_finite hf.mem).comp Prod.fst).mul (((areBounded_θ A).tensorPower j).comp Prod.snd)
  obtain ⟨e, S, hS, hfree, key⟩ := key _ _ _ hg L (by convert hL using 2; omega) u hu
  have : forms A (l + 8 * m) ≤ M₀.map (Submodule.subtype _) := by
    refine (congrArg (forms A) (by omega) |>.trans (hD S hS hfree)).trans_le ((mul_le_mul' le_rfl hj).trans ?_)
    rw [mul_comm, span_mul_span_pow, span_mul_span, span_le]
    rintro _ ⟨_, ⟨x, rfl⟩, P, hP, rfl⟩
    refine ⟨⟨_, (congrArg (forms A) (by omega)).le (forms_mul_le A _ _ (mul_mem_mul (hg.mem x) (hS hP)))⟩,
      by_contra fun h => ?_, rfl⟩
    obtain ⟨y, hy, h⟩ := H _ h e
    exact hy (key x P hP y h)
  exact hM₀ (eq_top_iff'.2 fun g => by simpa using this g.2)

end MainClauses.AnabelianReciprocity.Forms.Theta.Tower
