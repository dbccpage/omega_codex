import Gln.GaussianModel.FormsAsCovers.Cover.Base.BandProperties

noncomputable section

namespace FormsAsCovers.Cover.GraphMeasures
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Period FormsAsCovers.Powers.Bands FormsAsCovers.Close Link Real Filter Topology MeasureTheory

variable {Y : GaussianFoundations.Flow}

variable (Y) in
theorem integrable_weight : Integrable fun y => exp (-|Y.pos y| / 8) := by
  refine Y.measurePreserving_pos.integrable_comp_of_integrable (g := fun t => exp (-|t| / 8)) ((integrable_inv_one_add_sq.const_mul 128).mono' (by fun_prop) (.of_forall fun t => ?_))
  rw [norm_of_nonneg (exp_pos _).le, neg_div, exp_neg, le_mul_inv_iff₀ (by positivity), inv_mul_le_iff₀ (exp_pos _)]
  linarith [quadratic_le_exp_of_nonneg (x := |t| / 8) (by positivity), sq_abs t, abs_nonneg t]

theorem Late.exists_le {W} (h : Late 2 W) : ∃ M ≥ 0, ∀ t, W t ≤ M * exp (-(1 / 8 + 1) * |t|) := by
  obtain ⟨⟨A, a⟩, B, b⟩ := And.intro (h.mono (r := -(1 / 8 + 1)) (by norm_num)).le (h.mono (r := 1 / 8 + 1) (by norm_num)).le
  refine ⟨max |A| B, by positivity, fun t => ?_⟩
  obtain e | e := abs_choice t
  · grw [a, e, ← le_max_left, ← le_abs_self]
  · grw [b, e, ← le_max_right, neg_mul_neg]

theorem integrable_of_mem {θ : Y → ℝ} (m : θ ∈ weightDominated Y 2) (c : Continuous θ) : Integrable θ :=
  let ⟨_, w, l⟩ := m; let ⟨M, _, k⟩ := w.exists_le
  ((integrable_weight Y).const_mul M).mono' c.aestronglyMeasurable (.of_forall fun y => (l y).trans ((k _).trans (by gcongr _ * exp ?_; linarith [abs_nonneg (Y.pos y)])))

variable {L L' : Lin} [World L] [Arith L] [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Realisation N L'}
  {n : ℕ} [HasField n] {Γ : LanglandsGroupTheory.Labels N (Fld n)} {𝓕 : Set (flow Γ → ℝ)}

theorem Covers.exists_small {𝓔 𝔼 Θ} (h : Covers R 𝓔 𝓕 Θ) (sub : 𝓔 ≤ trueEquationBands R n 𝔼) (half : IsHalf Γ.group) {ε : ℝ} (e : 0 < ε) : ∃ δ > 0, ∀ W, Late 2 W →
    (∀ t, W t ≤ δ * exp (-|t| / 8)) → ∃ E ∈ 𝓔, IsTheta R.curve.square E ∧ profileDivisor Γ (W ∘ (flow Γ).pos) ≤ E ∧ Rules.comass E ≤ ε := by
  obtain ⟨ℓ, eq⟩ : ∃ ℓ : (Z → ℝ) →ₗ[ℝ] ℝ, ∀ f ∈ trueEquationBands R n 𝔼, ℓ f = Rules.comass f :=
    (LinearMap.exists_extend (⟨⟨(Rules.comass ·.1), fun a b => by simpa [Triple.deg₂] using (hasDegrees_of_mem a.2.1).deg₂_add (hasDegrees_of_mem b.2.1)⟩, by simp⟩ :
      trueEquationBands R n 𝔼 →ₗ[ℝ] ℝ)).imp fun _ e f m => DFunLike.congr_fun e ⟨f, m⟩
  obtain ⟨δ, d, above⟩ := h.exists_above ℓ (C := |Rules.comass (lift Γ.group Θ)|) (fun j => by
    rw [eq _ (sub (h.bump j).1), half.lift_move, Rules.comass_shift, mul_comm, Flow.exp]
    gcongr ?_ * Real.exp ?_; exacts [le_abs_self _, by simp; positivity]) e
  exact ⟨δ, d, fun W w l => let ⟨E, m, t, a, b⟩ := above W w l; ⟨E, m, t, a, eq E (sub m) ▸ b⟩⟩

theorem Covers.exists_comass {𝓔 𝔼 Θ θ} (h : Covers R 𝓔 𝓕 Θ) (sub : 𝓔 ≤ trueEquationBands R n 𝔼) (half : IsHalf Γ.group) (m : θ ∈ weightDominated _ 2) (c : Continuous θ) {ε : ℝ} (e : 0 < ε) :
    ∃ f ∈ 𝓔, profileDivisor Γ θ ≤ f ∧ |Rules.comass f - ∫ y, θ y| ≤ ε := by
  obtain ⟨δ₀, d, above⟩ := h.exists_small sub half (half_pos e)
  have lim (a : ℝ) {b : ℝ} (p : 0 < b) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 3 * δ * a ≤ b := nhdsWithin_le_nhds ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const p)
  obtain ⟨δ, ⟨small, tiny⟩, δ0 : 0 < δ⟩ := (((lim 1 d).and (lim (∫ y, exp (-|(flow Γ).pos y| / 8)) (half_pos e))).and self_mem_nhdsWithin).exists
  obtain ⟨W, w, le⟩ := id m
  obtain ⟨M, -, decay⟩ := w.exists_le
  obtain ⟨r, tail⟩ := ((tendsto_tail one_pos |M|).eventually_le_const δ0).exists
  have part {f : flow Γ → ℝ} (c : Continuous f) := h.exists_wedge (ψ := fun y => max (f y) 0 * Graph.Base.cut r ((flow Γ).pos y)) le_rfl
    ⟨fun _ => mul_nonneg (by simp) (cut_nonneg ..), by fun_prop, .intro (isCompact_abs_pos_sub_le (r + 1) 0) fun y n => by rw [cut_eq_zero (le_of_lt (by simpa using n)), mul_zero]⟩ δ0
  obtain ⟨⟨θ₁, m₁, W₁, w₁, s₁, n₁, -⟩, θ₂, m₂, W₂, w₂, s₂, n₂, -⟩ := And.intro (part c) (part c.neg)
  obtain ⟨V, v, top, near⟩ : ∃ V, Late 2 V ∧ (∀ t, V t ≤ 3 * δ * exp (-|t| / 8)) ∧ ∀ y, |θ y - (θ₁ - θ₂) y| ≤ V ((flow Γ).pos y) := by
    refine ⟨_, ((w₁.late zero_le_two).add (w₂.late zero_le_two)).add (w.mul (W' := (1 - Graph.Base.cut r ·)) (by fun_prop) (fun _ => sub_nonneg.2 (cut_le ..))
      fun _ => sub_le_self _ (cut_nonneg ..)), fun t => ?_, fun y => ?_⟩
    · have := le_of_abs_le (tail_le ((abs_of_nonneg (w.2 t)).trans_le (decay t)) zero_le_one r)
      grw [tail, show -(1 / 8) * |t| = -|t| / 8 by ring] at this
      dsimp; linarith [s₁ t, s₂ t]
    have k := sub_nonneg.2 (cut_le r ((flow Γ).pos y)); have l := abs_le.1 (le y); have x := abs_le.1 (n₁ y); have z := abs_le.1 (n₂ y)
    have := congrArg (· * Graph.Base.cut r ((flow Γ).pos y)) (max_zero_sub_max_neg_zero_eq_self (θ y))
    dsimp at z ⊢; rw [abs_le]; constructor <;> linarith [mul_le_mul_of_nonneg_left l.1 k, mul_le_mul_of_nonneg_left l.2 k]
  obtain ⟨E, mem, theta, big, few⟩ := above V v fun t => (top t).trans (by gcongr; linarith)
  have named := (profileDivisor Γ).map_sub .. ▸ sub_mem (h.mem m₁).1 (h.mem m₂).1
  refine ⟨_, add_mem named mem, sub_le_iff_le_add'.1 ((map_sub ..).ge.trans ((profileDivisor_mono (le_of_abs_le <| near ·)).trans big)), ?_⟩
  have close := norm_integral_le_of_norm_le (f := fun y => θ y - (θ₁ - θ₂) y) ((integrable_weight _).const_mul (3 * δ)) (.of_forall fun y => (near y).trans (top _))
  rw [integral_sub (integrable_of_mem m c) (integrable_of_mem (sub_mem (h.mem m₁).2 (h.mem m₂).2) ((h.continuous m₁).sub (h.continuous m₂))), integral_const_mul] at close
  have pos : 0 ≤ Rules.comass E := integral_nonneg fun u => mul_nonneg (Z.exp_pos u).le (theta.nonneg u)
  have add {f} (m : f ∈ trueEquationBands R n 𝔼) : Rules.comass (f + E) = Rules.comass f + Rules.comass E := by
    simpa [Triple.deg₂] using (hasDegrees_of_mem m.1).deg₂_add (hasDegrees_of_mem (sub mem).1)
  rw [add (sub named), profileDivisor_eq, Rules.comass_adj, Rules.mass, Fast.integral_band_eq, abs_le]
  constructor <;> linarith [abs_le.1 close]

end FormsAsCovers.Cover.GraphMeasures
