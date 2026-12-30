import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Components
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Liouville
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.Trace

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set MeasureTheory

variable {F : Type} [Field F] [Algebra Qbar F] {d : ℕ} {C : Coordinates F d} {ι : Qbar →+* ℂ}
  {R : AffineModel C} {W : IntermediateField Qbar F} {f : F} {e t : Set F}

theorem exists_denominator_span (he : IsLinearSystem W e) (hR : e ⊆ R.ring) : ∃ g ∈ R.ring, g ≠ 0 ∧
    ∃ b : Set F, b.Finite ∧ b ⊆ R.ring ∧ ∀ h : R.domain ι → ℂ, (∀ p, SmoothAt ℂ h p) →
      Integrable (fun p => ‖h p‖ ^ 2 / size e p ^ 2) → (fun p => value g p * h p) ∈ Submodule.span ℂ (value '' b) := by
  classical
  obtain ⟨T, hT⟩ := R.exists_diagonal (ι := ι)
  have hS := he.finite.union (finite_range fun a : T => a.1.2.1)
  obtain ⟨Δ, hx, h0, G, hG, hint⟩ := R.exists_integral_multiples hS
  have hΔ := R.adjoin_le hx
  obtain ⟨Q, hQ⟩ : ∃ Q, ∀ p : R.domain ι, value Δ p = MvPolynomial.eval ((R.domain ι).proj p) Q := by
    obtain ⟨Q, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval Qbar C.x).le hx
    exact ⟨_, fun p => AffineModel.value_aeval p Q⟩
  have growth f hf : ∀ᶠ k : ℕ in atTop, f ∈ R.ring → ∀ p : R.domain ι,
      ‖value Δ p‖ * ‖value f p‖ ≤ (2 + ‖(R.domain ι).proj p‖) ^ k :=
    (AffineModel.eventually_norm_le_pow (ι := ι) (range_subset_iff.2 R.x_mem) (hint f hf)).mono fun k hk hf p => by
      rw [← norm_mul, ← value_mul p hΔ hf]
      exact hk p _ (by simp) (forall_mem_range.2 fun i => (norm_le_pi_norm ((R.domain ι).proj p) i).trans (by simp))
  have proper x (hx : MvPolynomial.eval x Q ≠ 0) : ∃ U ∈ 𝓝 x, IsCompact ((R.domain ι).proj ⁻¹' U) := by
    obtain ⟨U, hU, hs, hc⟩ := local_compact_nhds (Q.continuous_eval.continuousAt.eventually_ne hx)
    refine ⟨U, hU, AffineModel.isCompact_of_bounded hG (hc.isClosed.preimage continuous_proj) fun f hf => ?_⟩
    obtain ⟨k, hk⟩ := (growth f (.inr hf)).exists
    obtain ⟨c, hc⟩ := hc.bddAbove_image (f := fun x => (2 + ‖x‖) ^ k / ‖MvPolynomial.eval x Q‖)
      (.div₀ (by fun_prop) Q.continuous_eval.norm.continuousOn fun x hx => norm_ne_zero_iff.2 (hs hx))
    refine ⟨c, fun p hp => le_trans ((le_div_iff₀' (norm_pos_iff.2 (hs hp))).2 ?_) (hc ⟨_, hp, rfl⟩)⟩
    exact hQ p ▸ hk (hG.le (Algebra.subset_adjoin hf)) p
  obtain ⟨k, hk⟩ := (hS.eventually_all.2 fun f hf => growth f (.inl hf)).exists
  obtain ⟨N, hN⟩ := Liouville.exists_degree Q (k + k)
  let b (j : T × (Fin d → Fin N)) : R.ring := j.1.1.1 * ∏ i, ⟨C.x i, R.x_mem i⟩ ^ (j.2 i : ℕ)
  refine ⟨Δ ^ 4, pow_mem hΔ 4, pow_ne_zero 4 h0, range fun j => (b j).1, finite_range _,
    range_subset_iff.2 fun j => (b j).2, fun h hh hi => ?_⟩
  let H (a : T) (p : R.domain ι) := value Δ p * value a.1.2.1 p * (value Δ p * h p)
  have hH a p : SmoothAt ℂ (H a) p :=
    ((smoothAt_value p _).mul (smoothAt_value p _)).mul ((smoothAt_value p _).mul (hh p))
  have bound a : ∀ᵐ p, (‖H a p‖ / (2 + ‖(R.domain ι).proj p‖) ^ (k + k)) ^ 2 ≤ ‖h p‖ ^ 2 / size e p ^ 2 := by
    filter_upwards [he.finite.eventually_all.2 fun s hs => ae_value_ne_zero (ι := ι) (hR hs) (he.ne_zero hs)] with p hp
    obtain ⟨s, hs, hsize⟩ := exists_size_eq p he.finite he.nonempty
    rw [← div_pow, hsize]
    gcongr ?_ ^ 2
    rw [div_le_div_iff₀ (by positivity) (norm_pos_iff.2 (hp s hs)), pow_add]
    calc _ = ‖h p‖ * (‖value Δ p‖ * ‖value a.1.2.1 p‖ * (‖value Δ p‖ * ‖value s p‖)) := by
          simp only [H, norm_mul]; ring
      _ ≤ _ := by grw [hk _ (.inr ⟨a, rfl⟩) a.1.2.2, hk s (.inl hs) (hR hs)]
  choose c hc using fun a => hN (fun x => ∑ p ∈ R.fibre ι x, H a p)
    (fun x hx => let ⟨U, hU, hc⟩ := proper x hx; AffineModel.differentiableAt_trace hU hc (hH a))
    (AffineModel.lintegral_trace_ne_top (w := fun x => (2 + ‖x‖) ^ (k + k)) (continuous_of_smoothAt (hH a)).measurable
      (by fun_prop) ((lintegral_mono_ae ((bound a).mono fun _ => ENNReal.ofReal_le_ofReal)).trans_lt hi.lintegral_lt_top).ne)
  refine mem_span_of_eq_sum (c := fun j => c j.1 j.2) (f := fun j => (b j).1) (fun p => ?_) fun j => ⟨j, rfl⟩
  have hb j : value (b j).1 p = value j.1.1.1.1 p * ∏ i, (R.domain ι).proj p i ^ (j.2 i : ℕ) := by
    change eval p (b j) = _
    simp only [b, map_mul, map_prod, map_pow]
    rfl
  simp only [Fintype.sum_prod_type, hb, mul_left_comm (c _ _), ← Finset.mul_sum, ← hc, ← hQ]
  calc _ = ∑ q ∈ R.fibre ι ((R.domain ι).proj p),
          (∑ a ∈ T, value a.1.1 p * value a.2.1 q) * (value Δ p ^ 2 * value Δ q ^ 2 * h q) := by
        rw [Finset.sum_congr rfl fun q hq => by rw [hT p q (AffineModel.mem_fibre.1 hq).symm]]
        simp [AffineModel.value_pow p hΔ, ← pow_add]
    _ = _ := by
        simp only [← Finset.sum_coe_sort T, Finset.mul_sum, Finset.sum_mul, H]
        exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

theorem exists_finite_span (he : IsLinearSystem W e) (hR : e ⊆ R.ring) : ∃ b : Set F, b.Finite ∧ b ⊆ R.ring ∧
    ∀ h : R.domain ι → ℂ, (∀ p, SmoothAt ℂ h p) → Integrable (fun p => ‖h p‖ ^ 2 / size e p ^ 2) →
      h ∈ Submodule.span ℂ (value '' b) := by
  obtain ⟨g, hg, h0, b, hb, hbR, H⟩ := exists_denominator_span (ι := ι) he hR
  let V := R.ring.toSubmodule ⊓ (Submodule.span Qbar b).comap (LinearMap.mulLeft Qbar g)
  obtain ⟨B, hB⟩ : V.FG := Submodule.fg_of_fg_map_injective (LinearMap.mulLeft Qbar g) (mul_right_injective₀ h0)
    ((Submodule.fg_span hb).of_le (Submodule.map_le_iff_le_comap.2 inf_le_right))
  have hBR : (B : Set F) ⊆ R.ring := fun f hf => (hB.le (Submodule.subset_span hf)).1
  refine ⟨B, B.finite_toSet, hBR, fun h hh hi => Submodule.span_le.2 ?_ (mem_span_of_value_mul (V := .span Qbar b)
    (Submodule.span_le.2 hbR) (continuous_of_smoothAt hh) hg h0
      (Submodule.span_mono (image_mono Submodule.subset_span) (H h hh hi)))⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨n, a, f, rfl⟩ := Submodule.mem_span_set'.1 (hB.ge hf)
  refine mem_span_of_eq_sum (c := fun j => ι (a j)) (fun p => ?_) fun j => (f j).2
  simp only [AffineModel.value_sum p _ fun j => R.ring.smul_mem (hBR (f j).2) _, AffineModel.value_smul p _ (hBR (f _).2)]

theorem exists_dominated_near (he : IsLinearSystem W e) (hR : e ⊆ R.ring) {h : R.domain ι → ℂ}
    (hh : h ∈ Submodule.span ℂ (value '' (R.ring : Set F))) {c ε : ℝ} (hc : ∀ p, ‖h p‖ ≤ c * size e p) (hε : 0 < ε) :
    ∃ f ∈ R.ring, Dominated (NumberField.place ι) e (c + ε) f ∧ ∀ p, ‖value f p - h p‖ ≤ ε * size e p := by
  obtain ⟨n, b, f, hb, hf, hsum⟩ := exists_independent_sum (V := R.ring.toSubmodule) le_rfl hh
  have hsec j : f j ∈ sections ⊤ e := (mem_sections he.nonempty).2 ⟨trivial, fun z => by
    obtain ⟨s, hs, hle⟩ := he.exists_inChart_le_one (NumberField.place ι) z
    obtain ⟨l, hl⟩ := exists_approaches ι z
    have h0 := he.ne_zero hs.1
    refine ⟨s, hs.1, _, hl.div_mem (f := f) hb h0 (|c| * 2) ?_ j, (div_mul_cancel₀ _ h0).symm⟩
    filter_upwards [hl.ring_le R, hl.ne_zero h0, he.finite.eventually_all.2 fun s' hs' =>
      (hl.tendsto_div h0 (hs.2 s' hs')).norm.eventually_le_const ((hle s' hs').trans_lt one_lt_two)] with y hy h0 h2
    obtain ⟨s', hs', hsize⟩ := exists_size_eq (point ι y hy) he.finite he.nonempty
    have := h2 s' hs'
    rw [norm_div, div_le_iff₀ (by simpa)] at this
    simp only [← value_point y hy (hf _), ← hsum]
    grw [hc, hsize, value_point y hy (hR hs'), mul_assoc, ← this, ← le_abs_self]⟩
  choose m _ hm using fun j => exists_dominated he.finite he.nonempty (hsec j)
  obtain ⟨a, ha⟩ : ∃ a : Fin n → Qbar, ∑ j, ‖ι (a j) - b j‖ * m j < ε :=
    (DenseRange.piMap fun _ : Fin n => denseRange_of_isAlgClosed ι).exists_mem_open
      (s := {x : Fin n → ℂ | ∑ j, ‖x j - b j‖ * m j < ε}) (isOpen_lt (by fun_prop) continuous_const) ⟨b, by simpa⟩
  have hmem : ∑ j, a j • f j ∈ R.ring := sum_mem fun j _ => R.ring.smul_mem (hf j) _
  have near p : ‖value (∑ j, a j • f j) p - h p‖ ≤ ε * size e p := by
    have := size_nonneg (e := e) p
    grw [← ha, hsum, AffineModel.value_sum p _ fun j => R.ring.smul_mem (hf j) _, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [AffineModel.value_smul p _ (hf j), ← sub_mul, mul_assoc]
    exact norm_mul_le_of_le le_rfl (norm_value_le p he.finite hR ((hm j _).2 (by simp)))
  obtain ⟨G, hG⟩ := R.fg
  refine ⟨_, hmem, dominated_of_general (isNontrivial_place ι) he G.finite_toSet fun z hz => ?_, near⟩
  have hz : R.ring ≤ z.subalgebra := hG ▸ Algebra.adjoin_le fun g hg => (hz g hg).1
  obtain ⟨s, hs, hsize⟩ := exists_size_eq (point ι z hz) he.finite he.nonempty
  refine ⟨s, hs, ?_⟩
  simpa only [add_sub_cancel, ← add_mul, hsize, value_point z hz hmem, value_point z hz (hR hs), NumberField.place_apply]
    using norm_add_le_of_le (hc (point ι z hz)) (near (point ι z hz))

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
