import Gln.AnabelianGeometry.TeichmullerForms.Theta.Holomorphic.DenseOpenFilter

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Theta.Holomorphic
open Filter Topology Asymptotics Metric MeasureTheory

variable {X V W E : Type*} [TopologicalSpace X] [AddCommGroup X]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {z : X → V} {κ : X → W} {R : W × V → V} {w y : X} {j : E →+ X}

structure IsAdditionLaw (z : X → V) (κ : X → W) (R : W × V → V) : Prop where
  continuousAt : ∀ᶠ x in generic X, ContinuousAt z x
  eq : ∀ᶠ q in generic (X × X),
    ContinuousAt κ q.1 ∧ ContDiffAt ℂ 1 R (κ q.1, z q.2) ∧ z (q.1 + q.2) = R (κ q.1, z q.2)

def Transports (z : X → V) (M : V →L[ℂ] V) (w y : X) : Prop :=
  (fun q : X × X => z (w + q.1 + q.2) - z (w + q.1) - M (z (y + q.2) - z y)) =o[𝓝 0] fun q => z (y + q.2) - z y

def HasEscapeBound (z : X → V) (w : X) : Prop :=
  ∃ N ∈ 𝓝 (0 : X), ∀ h ∈ N, ∀ n : ℕ, (∀ k ≤ n, k • h ∈ N) → ∀ s ∈ N, n * ‖z (w + s + h) - z (w + s)‖ ≤ 3

theorem Transports.isLittleO {M : V →L[ℂ] V} (h : Transports z M w y) :
    (fun h => z (w + h) - z w - M (z (y + h) - z y)) =o[𝓝 0] fun h => z (y + h) - z y := by
  simpa [Function.comp_def] using IsLittleO.comp_tendsto h ((Continuous.prodMk_right 0).tendsto 0)

theorem Transports.hasFDerivAt {M : V →L[ℂ] V} (h : Transports z M w y) (hj : Continuous j) {L : E →L[ℝ] V}
    (hL : HasFDerivAt (fun v => z (y + j v)) L 0) :
    HasFDerivAt (fun v => z (w + j v)) ((M.restrictScalars ℝ).comp L) 0 := by
  have h₁ := (h.isLittleO.comp_tendsto (hj.tendsto' 0 0 j.map_zero)).trans_isBigO (k := fun v : E => v - 0)
    (by simpa [Function.comp_def] using hL.isBigO_sub)
  exact .of_isLittleO ((h₁.add ((M.isBigO_comp _ _).trans_isLittleO hL.isLittleO)).congr_left fun v => by simp)

theorem HasEscapeBound.frequently_differentiableAt [FiniteDimensional ℝ E] [FiniteDimensional ℂ V]
    (h : HasEscapeBound z w) (hj : Continuous j) : ∃ᶠ u in 𝓝 0, DifferentiableAt ℝ (fun v => z (w + j v)) u := by
  obtain ⟨N, hN, h⟩ := h
  obtain ⟨r, hr, hrN⟩ := nhds_basis_closedBall.mem_iff.1 (hj.tendsto' 0 0 j.map_zero hN)
  replace hrN (v : E) (hv : ‖v‖ ≤ r) : j v ∈ N := hrN (mem_closedBall_zero_iff.2 hv)
  have : LipschitzOnWith (6 / r).toNNReal (fun v => z (w + j v)) (ball 0 (r / 2)) := .of_dist_le' fun u hu v hv => by
    obtain rfl | huv := eq_or_ne u v
    · simp
    rw [mem_ball_zero_iff] at hu hv
    have h₀ : 0 < ‖u - v‖ := norm_sub_pos_iff.2 huv
    have h₁ : ‖u - v‖ ≤ r := by linarith [norm_sub_le u v]
    have h₂ := h _ (hrN _ h₁) ⌊r / ‖u - v‖⌋₊ (fun k hk => map_nsmul j k _ ▸ hrN _ (norm_nsmul_le.trans
      ((le_div_iff₀ h₀).1 ((Nat.le_floor_iff (by positivity)).1 hk)))) _ (hrN v (by linarith))
    rw [map_sub, add_add_sub_cancel] at h₂
    have h₃ := (mul_le_mul_of_nonneg_right (Nat.div_two_lt_floor ((one_le_div h₀).2 h₁)).le (norm_nonneg _)).trans h₂
    rw [dist_eq_norm, dist_eq_norm]
    field_simp at h₃ ⊢
    linarith
  borelize E
  exact ((mem_closure_iff_frequently.1 (Measure.dense_of_ae
    (this.ae_differentiableWithinAt_of_mem (μ := .addHaar)) 0)).and_eventually (ball_mem_nhds 0 (half_pos hr))).mono
      fun u hu => (hu.1 hu.2).differentiableAt (isOpen_ball.mem_nhds hu.2)

variable [IsTopologicalAddGroup X]

theorem Transports.hasEscapeBound {M M' : V →L[ℂ] V} (h : Transports z M w y) (h' : Transports z M' y w)
    (hz : ContinuousAt z w) : HasEscapeBound z w := by
  have hs := continuous_snd.tendsto (0 : X × X)
  have h₁ := ((IsLittleO.sub h (h.isLittleO.comp_tendsto hs)).trans_isBigO
    ((h'.isLittleO.isBigO.congr_of_sub.2 (M'.isBigO_comp _ _)).comp_tendsto hs)).def one_half_pos
  have h₂ := (hz.tendsto.comp ((continuous_const.add continuous_fst).tendsto' (0 : X × X) w (add_zero w))).eventually
    (closedBall_mem_nhds _ one_pos)
  obtain ⟨N, hN, hb⟩ := eventually_prod_self_iff'.1 ((h₁.and h₂).filter_mono nhds_prod_eq.ge)
  simp only [Function.comp_apply, sub_sub_sub_cancel_right, dist_eq_norm, Pi.add_apply] at hb
  refine ⟨N, hN, fun h hh n hn s hs => ?_⟩
  have h₃ := norm_sum_le_of_le (Finset.range n) fun k hk => (hb _ (hn k (Finset.mem_range.1 hk).le) h hh).1
  simp only [add_assoc, ← succ_nsmul] at h₃
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub fun k => z (w + k • h), norm_sub_rev] at h₃
  replace h₃ := (norm_sub_norm_le _ _).trans h₃
  simp only [Finset.sum_const, Finset.card_range, RCLike.norm_nsmul ℝ, nsmul_eq_mul, zero_smul, add_zero] at h₃
  linarith [(hb _ (hn n le_rfl) h hh).2,
    mul_le_mul_of_nonneg_left ((norm_sub_norm_le _ _).trans (hb s hs h hh).1) n.cast_nonneg]

namespace IsAdditionLaw
variable (h : IsAdditionLaw z κ R)
include h

theorem transports : ∀ᶠ q in generic (X × X), ∃ M, Transports z M q.1 q.2 := by
  suffices ∀ᶠ q in generic (X × X), ∃ M, Transports z M (q.1 + q.2) q.2 by simpa using generic_shear this
  filter_upwards [generic_nhds h.eq, generic_snd h.continuousAt] with ⟨x, y⟩ he hy
  obtain ⟨hx, hR, -⟩ := he.self_of_nhds
  have t₁ : Tendsto (fun q : X × X => (x + q.1, y + q.2)) (𝓝 0) (𝓝 (x, y)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have t₂ : Tendsto (fun q : X × X => (x + q.1, y)) (𝓝 0) (𝓝 (x, y)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hc := (hx.prodMap hy).tendsto
  refine ⟨(fderiv ℂ R (κ x, z y)).comp (.inr ℂ W V), .of_norm_right <|
    ((hR.hasStrictFDerivAt one_ne_zero).isLittleO.comp_tendsto
      ((hc.comp t₁).prodMk_nhds (hc.comp t₂))).norm_right.congr' ?_ (.of_forall fun q => by simp)⟩
  filter_upwards [t₁.eventually he, t₂.eventually he] with q h₁ h₂
  simp only [Function.comp_apply, Prod.map_apply, ← h₁.2.2, ← h₂.2.2, Prod.mk_sub_mk, sub_self, add_right_comm x y,
    ← add_assoc]
  rfl

theorem hasEscapeBound : ∀ᶠ w in generic X, HasEscapeBound z w := by
  filter_upwards [h.continuousAt, generic_exists (h.transports.and (generic_homeomorph (.prodComm X X) h.transports))
    (eventually_true (𝓝 0))] with w hw ⟨y, _, ⟨M, hM⟩, M', hM'⟩
  exact hM.hasEscapeBound hM' hw

theorem exists_periods : ∃ N ∈ 𝓝 (0 : X), ∀ a, (∀ k : ℕ, k • a ∈ N) → ∀ᶠ w in generic X, z (w + a) = z w := by
  obtain ⟨y, N, hN, hb⟩ := h.hasEscapeBound.exists
  refine ⟨N, hN, fun a ha => ?_⟩
  have : ∀ᶠ w in 𝓝 y, z (w + a) = z w := by
    rw [← map_add_left_nhds_zero, eventually_map]
    filter_upwards [hN] with s hs
    by_contra hne
    obtain ⟨n, hn⟩ := exists_lt_nsmul (norm_sub_pos_iff.2 hne) 3
    exact (hb a (by simpa using ha 1) n (fun k _ => ha k) s hs).not_gt (by simpa using hn)
  filter_upwards [generic_exists (generic_shear (h.eq.and (generic_add_const h.eq (0, a)))) this]
    with w ⟨y, hy, ⟨_, _, h₁⟩, _, _, h₂⟩
  simpa [hy, ← h₁, ← add_assoc] using h₂

theorem differentiableAt [FiniteDimensional ℝ E] [FiniteDimensional ℂ V] (hj : Continuous j) :
    ∀ᶠ w in generic X, DifferentiableAt ℝ (fun v => z (w + j v)) 0 := by
  filter_upwards [generic_exists ((generic_nhds h.transports).and (generic_snd h.hasEscapeBound))
    (eventually_true (𝓝 0))] with w ⟨y, _, hM, hy⟩
  have : Tendsto (fun u => (w, y + j u)) (𝓝 0) (𝓝 (w, y)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨u, hu, M, hM⟩ := ((hy.frequently_differentiableAt hj).and_eventually (this.eventually hM)).exists
  rw [← add_zero u, ← differentiableAt_comp_add_left] at hu
  simp only [map_add, ← add_assoc] at hu
  exact (hM.hasFDerivAt hj hu.hasFDerivAt).differentiableAt

end IsAdditionLaw

end MainClauses.AnabelianReciprocity.Forms.Theta.Holomorphic
