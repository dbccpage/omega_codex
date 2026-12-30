import Gln.AnabelianGeometry.TeichmullerForms.Siegel.HeckeCombinations
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Ordinary

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel
open Matrix Filter Topology

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

variable {R : Type} [CommRing R] {ψ : ℚ_[p] → R} {θ : (n ⊕ n → ℚ_[p]) → R} {α : Type} {v : α → MulRingSeminorm R}

theorem exists_limit_seminorm (𝒰 : Ultrafilter α) (hv : ∀ i, IsNonarchimedean (v i)) {B : R → ℝ}
    (hB : ∀ i f, v i f ≤ B f) :
    ∃ L : MulRingSeminorm R, IsNonarchimedean L ∧ ∀ f, Tendsto (v · f) 𝒰 (𝓝 (L f)) := by
  have (f : R) : ∃ x, Tendsto (v · f) 𝒰 (𝓝 x) :=
    ((isCompact_Icc (a := 0) (b := B f)).ultrafilter_le_nhds' (𝒰.map (v · f))
      (univ_mem' (f := 𝒰.toFilter) fun i => ⟨apply_nonneg _ _, hB i f⟩)).imp fun _ h => h.2
  choose L hL using this
  exact ⟨
    { toFun := L
      map_zero' := tendsto_nhds_unique (hL 0) (by simp)
      map_one' := tendsto_nhds_unique (hL 1) (by simp)
      neg' f := tendsto_nhds_unique (hL _) (by simpa using hL f)
      map_mul' f g := tendsto_nhds_unique (hL _) (by simpa using (hL f).mul (hL g))
      add_le' f g := le_of_tendsto_of_tendsto' (hL _) ((hL f).add (hL g)) fun i => map_add_le_add _ _ _ },
    fun f g => le_of_tendsto_of_tendsto' (hL _) ((hL f).max (hL g)) fun i => hv i f g, hL⟩

variable [IsDomain R] [Algebra ℚ R] [Countable R]

theorem IsThetaFamily.eventually_forall_le (h : IsThetaFamily ψ θ) {𝓕 : Filter α}
    (hv : ∀ i, IsNonarchimedean (v i)) (hvp : ∀ i, v i p = (p : ℝ)⁻¹) {L : R → ℝ}
    (hL : ∀ f, Tendsto (v · f) 𝓕 (𝓝 (L f))) {z} (hz : 0 < L (θ z)) {N M : ℝ} (hN : ∀ w, L (θ w) ≤ N)
    (hM : N < M) : ∀ᶠ i in 𝓕, ∀ w, v i (θ w) ≤ M := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.one_lt
  obtain ⟨m, hNm, hmM⟩ := exists_between hM
  obtain ⟨δ, hδ, hδz⟩ := exists_between hz
  have hm : 0 < m := by linarith [hN z]
  have hM0 : 0 < M := hm.trans hmM
  obtain ⟨l, hl⟩ : ∃ l : ℕ, ((p ^ (2 * l) : ℕ) : ℝ) ^ Fintype.card n * (m / M) ^ p ^ (2 * l) < δ / M := by
    simp only [pow_mul p]
    exact (((tendsto_pow_const_mul_const_pow_of_lt_one (Fintype.card n) (by positivity)
      ((div_lt_one hM0).2 hmM)).comp (tendsto_pow_atTop_atTop_of_one_lt
        (one_lt_pow₀ hp.one_lt two_ne_zero))).eventually (gt_mem_nhds (by positivity))).exists
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ‖z‖ hp1
  obtain ⟨T, -, hT, cover⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0 : n ⊕ n → ℚ_[p]) (p ^ (j + 2 * l))) one_pos
  filter_upwards [hT.eventually_all.2 fun w _ => (hL (θ w)).eventually (ge_mem_nhds ((hN w).trans_lt hNm)),
    (hL (θ z)).eventually (le_mem_nhds hδz)] with i hi hiz y
  obtain ⟨K, _, x, ι, a, ha, hx⟩ := exists_residueField (v i) (hv i)
  have key := IsThetaNull.pow_mul_le (ι := ι) (ψ := x ∘ ψ) (ϑ := x ∘ θ) (h (ι.comp x)) a ha (j := j) (l := l)
    (m := m) (fun w hw => by
      obtain ⟨t, ht, hw⟩ := Set.mem_iUnion₂.1 (cover (mem_closedBall_zero_iff.2 hw))
      rw [Function.comp_apply, hx, ← add_sub_cancel t w, h.add_integral t (mem_ball_iff_norm.1 hw).le,
        map_mul, h.seminorm_char, one_mul]
      exact hi t ht) y (hj.le.trans (pow_le_pow_right₀ hp1.le le_self_add))
  simp only [← map_natCast x, Function.comp_apply, hx, hvp] at key
  rw [inv_pow, mul_assoc, inv_mul_le_iff₀ (by positivity)] at key
  rw [Nat.cast_pow, ← pow_mul, div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity),
    ← mul_pow_sub_one (pow_ne_zero _ hp.ne_zero) M, ← mul_assoc, div_mul_cancel₀ _ hM0.ne', mul_comm δ] at hl
  by_contra! hy
  exact (key.trans_lt hl).not_ge (by gcongr)

theorem IsThetaFamily.exists_translate_eventually (h : IsThetaFamily ψ θ) {z} (hz : θ z = 1) (𝒰 : Ultrafilter α)
    (hv : ∀ i, IsNonarchimedean (v i)) (hvp : ∀ i, v i p = (p : ℝ)⁻¹) {B : R → ℝ} (hB : ∀ i f, v i f ≤ B f)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) : ∃ θ' a b, IsLinearTranslate ψ θ θ' ∧ ∀ᶠ i in 𝒰,
      v i (withChar ψ ((descend ψ)^[3] θ') a b) ≠ 0 ∧
        ∀ w, r * v i (θ' w) ≤ v i (withChar ψ ((descend ψ)^[3] θ') a b) := by
  obtain ⟨L, hL, lim⟩ := exists_limit_seminorm 𝒰 hv hB
  obtain ⟨K, _, x, ι, w, hw, hx⟩ := exists_residueField L hL
  obtain ⟨r', hrr', hr'⟩ := exists_between hr.2
  obtain ⟨u, u', i, l, a, b, hu, hu', hs⟩ := IsThetaNull.exists_anticanonical_translate (ι := ι) (ψ := x ∘ ψ)
    (ϑ := x ∘ θ) (h (ι.comp x)) (fun e => by simpa [hz] using congrFun e z) w hw hr'
  rw [Function.comp_assoc, ← comp_iterate_ascend, Function.comp_assoc, ← comp_iterate_descend,
    ← comp_iterate_descend, ← apply_withChar, ← w.pos_iff] at hs
  simp only [Function.comp_apply, hx] at hs
  have ht := ((((IsLinearTranslate.refl h).comp_act hu).iterate_ascend i).comp_act hu').iterate_descend l
  generalize (descend ψ)^[l] ((ascend ψ)^[i] (θ ∘ act u) ∘ act u') = θ' at hs ht
  refine ⟨θ', a, b, ht, ?_⟩
  generalize withChar ψ ((descend ψ)^[3] θ') a b = s at hs
  obtain ⟨y, hy⟩ : ∃ y, x (θ' y) ≠ 0 := by
    by_contra! h0
    have : CharZero K := ι.charZero
    simpa [hz] using ht.recover (RingHom.ker x).toAddSubmonoid (fun _ _ => Ideal.mul_mem_left _ _)
      (by simp [(Fact.out : p.Prime).ne_zero]) h0 z
  obtain ⟨M, hM, hM'⟩ := exists_between (div_lt_div_of_pos_left hs.1 hr.1 hrr')
  filter_upwards [ht.family.eventually_forall_le hv hvp lim (hx _ ▸ w.pos hy)
    (fun y => (le_div_iff₀' (hr.1.trans hrr')).2 (hs.2 y)) hM, (lim s).eventually_ne hs.1.ne',
    (lim s).eventually (le_mem_nhds ((lt_div_iff₀' hr.1).1 hM'))] with j h₁ h₂ h₃
  exact ⟨h₂, fun y => (mul_le_mul_of_nonneg_left (h₁ y) hr.1.le).trans h₃⟩

end MainClauses.AnabelianReciprocity.Forms.Siegel
