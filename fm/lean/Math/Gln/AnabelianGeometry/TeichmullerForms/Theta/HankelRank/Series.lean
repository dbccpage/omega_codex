import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.GramDeterminant

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta
open Matrix Filter Topology ComplexConjugate
open scoped ComplexOrder

variable {S X Ω ι : Type}

variable (S X) in
def sameCells : Filter ((S × X × X) × (S × X × X)) where
  sets := {R | ∃ (T : Type) (_ : Finite T) (α : S → X → T),
    ∀ z z' : S × X × X, α z.1 z.2.1 = α z'.1 z'.2.1 → α z.1 z.2.2 = α z'.1 z'.2.2 → (z, z') ∈ R}
  univ_sets := ⟨Unit, inferInstance, fun _ _ => (), by simp⟩
  sets_of_superset := fun ⟨T, hT, α, h⟩ hs => ⟨T, hT, α, fun z z' a b => hs (h z z' a b)⟩
  inter_sets := fun ⟨T, _, α, h⟩ ⟨T', _, α', h'⟩ => ⟨T × T', inferInstance, fun s x => (α s x, α' s x),
    fun z z' a b => ⟨h z z' congr($a.1) congr($b.1), h' z z' congr($a.2) congr($b.2)⟩⟩

structure FewPatterns (f : S × X × X → ℂ) : Prop where
  bounded : ∃ C, ∀ z, ‖f z‖ ≤ C
  tendsto : Tendsto (fun z => f z.1 - f z.2) (sameCells S X) (𝓝 0)

namespace FewPatterns
variable {f g : S × X × X → ℂ}

theorem const (c : ℂ) : FewPatterns fun _ : S × X × X => c := ⟨⟨_, fun _ => le_rfl⟩, by simp [tendsto_const_nhds]⟩

theorem of_bounded (a : S → X → ℂ) {C : ℝ} (h : ∀ s x, ‖a s x‖ ≤ C) :
    FewPatterns (fun z => a z.1 z.2.1) ∧ FewPatterns fun z => a z.1 z.2.2 := by
  have (ε : ℝ) (hε : 0 < ε) : ∀ᶠ z in sameCells S X,
      dist (a z.1.1 z.1.2.1 - a z.2.1 z.2.2.1) 0 < ε ∧ dist (a z.1.1 z.1.2.2 - a z.2.1 z.2.2.2) 0 < ε := by
    obtain ⟨T, -, hT, hc⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : ℂ) C) (half_pos hε)
    have this (s x) : ∃ t : T, dist (a s x) t < ε / 2 := by simpa using hc (mem_closedBall_zero_iff.2 (h s x))
    choose α hα using this
    have this {s x s' x'} (e : α s x = α s' x') : dist (a s x - a s' x') 0 < ε := by
      rw [dist_zero_right, ← dist_eq_norm, ← add_halves ε]
      exact (dist_triangle_right _ _ _).trans_lt (add_lt_add (hα s x) (e ▸ hα s' x'))
    exact ⟨T, hT, α, fun _ _ e e' => ⟨this e, this e'⟩⟩
  exact ⟨⟨⟨C, fun _ => h _ _⟩, Metric.tendsto_nhds.2 fun ε hε => (this ε hε).mono fun _ => And.left⟩,
    ⟨C, fun _ => h _ _⟩, Metric.tendsto_nhds.2 fun ε hε => (this ε hε).mono fun _ => And.right⟩

theorem add (hf : FewPatterns f) (hg : FewPatterns g) : FewPatterns fun z => f z + g z :=
  ⟨⟨_, fun z => norm_add_le_of_le (hf.1.choose_spec z) (hg.1.choose_spec z)⟩,
    by simpa [add_sub_add_comm] using hf.2.add hg.2⟩

theorem mul (hf : FewPatterns f) (hg : FewPatterns g) : FewPatterns fun z => f z * g z := by
  obtain ⟨⟨C, hC⟩, hf⟩ := hf
  obtain ⟨⟨D, hD⟩, hg⟩ := hg
  refine ⟨⟨_, fun z => norm_mul_le_of_le (hC z) (hD z)⟩, ?_⟩
  convert (hf.zero_mul_isBoundedUnder_le (g := g ∘ Prod.fst) (isBoundedUnder_of ⟨D, fun _ => hD _⟩)).add
    (hg.zero_mul_isBoundedUnder_le (g := f ∘ Prod.snd) (isBoundedUnder_of ⟨C, fun _ => hC _⟩))
    using 2 <;> simp only [Function.comp, add_zero]
  ring

theorem sum {s : Finset ι} {f : ι → S × X × X → ℂ} (h : ∀ i ∈ s, FewPatterns (f i)) :
    FewPatterns fun z => ∑ i ∈ s, f i z :=
  Finset.sum_fn s f ▸ Finset.sum_induction f FewPatterns (fun _ _ => add) (const 0) h

theorem of_approx (h : ∀ ε > 0, ∃ g, FewPatterns g ∧ ∀ z, ‖f z - g z‖ ≤ ε) : FewPatterns f := by
  refine ⟨?_, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  · obtain ⟨g, ⟨⟨C, hC⟩, -⟩, h⟩ := h 1 one_pos
    exact ⟨1 + C, fun z => by simpa using norm_add_le_of_le (h z) (hC z)⟩
  obtain ⟨g, hg, h⟩ := h (ε / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 hg.2 (ε / 3) (by positivity)] with z hz
  simp only [dist_zero_right, ← dist_eq_norm] at h hz ⊢
  linarith [dist_triangle4 (f z.1) (g z.1) (g z.2) (f z.2), h z.1, h z.2, dist_comm (g z.2) (f z.2)]

end FewPatterns

structure IsPatternSeries (v : S × X × X → ι → ℂ) (c : Ω → ℝ) (C : ℝ) (u : Ω → S × X × X → ι → ℂ) : Prop where
  nonneg : ∀ ω, 0 ≤ c ω
  weights : HasSum c C
  norm_le : ∀ ω z l, ‖u ω z l‖ ≤ 1
  hasSum : ∀ z l, HasSum (fun ω => c ω * u ω z l) (v z l)
  patterns : ∀ ω l l', FewPatterns fun z => u ω z l * conj (u ω z l')

namespace IsPatternSeries
variable {v : S × X × X → ι → ℂ} {c : Ω → ℝ} {C : ℝ} {u : Ω → S × X × X → ι → ℂ}

def axes (_ : IsPatternSeries v c C u) (s : Finset Ω) (z : S × X × X) : Matrix ι s ℂ :=
  of fun l ω => √(2 * C * c ω) * u ω z l

variable (h : IsPatternSeries v c C u)
include h

theorem weight_nonneg (ω : Ω) : 0 ≤ 2 * C * c ω :=
  mul_nonneg (mul_nonneg zero_le_two (h.weights.nonneg h.nonneg)) (h.nonneg ω)

theorem axes_mul (s : Finset Ω) (z : S × X × X) (l l' : ι) : (h.axes s z * (h.axes s z)ᴴ) l l' =
    ∑ ω ∈ s, (2 * C * c ω : ℝ) * (u ω z l * conj (u ω z l')) := by
  rw [← s.sum_coe_sort]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← Real.mul_self_sqrt (h.weight_nonneg ω)]
  simp only [axes, conjTranspose_apply, of_apply, Complex.star_def, map_mul, Complex.conj_ofReal,
    Complex.ofReal_mul]
  ring

variable [Fintype ι] [DecidableEq ι] [Nonempty ι] [Nonempty S] [Nonempty X]

theorem gramBound {t b b' : ℝ} (ht : 0 < t) (hb : 0 < b) (hb' : b < b')
    (hdet : ∀ s z, ‖((t : ℂ) • 1 + h.axes s z * (h.axes s z)ᴴ).det‖ < b ^ Fintype.card ι) :
    GramBound v b' := by
  obtain ⟨δ, hδ, hδt⟩ := (ContinuousAt.eventually_lt (f := fun δ : ℝ => (2 * δ ^ 2 + δ) * Fintype.card ι)
    (g := fun _ => t) (x₀ := 0) (by fun_prop) (by fun_prop) (by simpa)).exists_gt
  obtain ⟨s, hs⟩ := (Tendsto.eventually_const_lt (sub_lt_self C hδ) h.weights).exists
  have htail (z l) : ‖v z l - ∑ ω ∈ s, c ω * u ω z l‖ ≤ δ :=
    ((s.hasSum_iff_compl.1 (h.hasSum z l)).norm_le_of_bounded (s.hasSum_iff_compl.1 h.weights) fun ω =>
      (norm_mul_le_of_le (Complex.norm_of_nonneg (h.nonneg ω)).le (h.norm_le ω z l)).trans_eq
        (mul_one _)).trans (by linarith)
  let A (z) := h.axes s z * (h.axes s z)ᴴ
  have hA (l l') : FewPatterns (A · l l') := by
    simp only [A, axes_mul]
    exact .sum fun ω _ => (FewPatterns.const _).mul (h.patterns ω l l')
  obtain ⟨T, _, α, hα⟩ := eventually_all.2 fun l => eventually_all.2 fun l' =>
    (tendsto_zero_iff_norm_tendsto_zero.1 (hA l l').2).eventually_le_const hδ
  refine gramBound_of_cells α α hb hb' fun τ => ?_
  let z' := Function.invFun (fun z : S × X × X => (α z.1 z.2.1, α z.1 z.2.2)) τ
  refine ⟨(t : ℂ) • 1 + A z', (PosDef.one.smul (by positivity)).add_posSemidef
    (posSemidef_self_mul_conjTranspose _), hdet s z', fun a x y e ξ => ?_⟩
  have e := e.trans (Function.invFun_eq (f := fun z : S × X × X => (α z.1 z.2.1, α z.1 z.2.2))
    ⟨(a, x, y), e⟩).symm
  have hz : ∀ l l', ‖(A (a, x, y) - A z') l l'‖ ≤ δ := hα (a, x, y) z' congr($e.1) congr($e.2)
  generalize (a, x, y) = z at hz
  have hdot {w : ι → ℂ} {r : ℝ} (hw : ∀ l, ‖w l‖ ≤ r) : ‖star ξ ⬝ᵥ w‖ ≤ (∑ l, ‖ξ l‖) * r := by
    rw [Finset.sum_mul]
    exact norm_sum_le_of_le _ fun l _ => norm_mul_le_of_le (norm_star _).le (hw l)
  have h1 : ‖star ξ ⬝ᵥ v z‖ ≤ ∑ ω ∈ s, c ω * ‖star ξ ⬝ᵥ u ω z‖ + (∑ l, ‖ξ l‖) * δ := by
    rw [← add_sub_cancel (∑ ω ∈ s, c ω • u ω z) (v z), dotProduct_add, dotProduct_sum]
    exact norm_add_le_of_le (norm_sum_le_of_le _ fun ω _ => by simp [abs_of_nonneg (h.nonneg ω)])
      (hdot fun l => by simpa using htail z l)
  have h2 : 2 * (∑ ω ∈ s, c ω * ‖star ξ ⬝ᵥ u ω z‖) ^ 2 ≤ (star ξ ⬝ᵥ A z *ᵥ ξ).re := by
    have hc := h.nonneg
    calc _ ≤ 2 * (C * ∑ ω ∈ s, c ω * ‖star ξ ⬝ᵥ u ω z‖ ^ 2) := by
          gcongr
          exact (s.sum_sq_le_sum_mul_sum_of_sq_le_mul (fun ω _ => hc ω)
            (fun ω _ => mul_nonneg (hc ω) (sq_nonneg ‖star ξ ⬝ᵥ u ω z‖)) fun _ _ => le_of_eq (by ring)).trans
            (mul_le_mul_of_nonneg_right (sum_le_hasSum s (fun ω _ => hc ω) h.weights)
              (s.sum_nonneg fun ω _ => mul_nonneg (hc ω) (sq_nonneg _)))
      _ = _ := by
          rw [dotProduct_mul_conjTranspose_mulVec, Complex.ofReal_re, ← mul_assoc, Finset.mul_sum,
            ← s.sum_coe_sort]
          refine Finset.sum_congr rfl fun ω _ => ?_
          have : ((h.axes s z)ᴴ *ᵥ ξ) ω = √(2 * C * c ω) * star (star ξ ⬝ᵥ u ω z) := by
            simp [axes, mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
          rw [this, norm_mul, norm_star, mul_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (h.weight_nonneg ω), ← mul_assoc]
  have h3 := (Complex.re_le_norm _).trans <| hdot (w := (A z - A z') *ᵥ ξ) fun l =>
    norm_sum_le_of_le .univ fun l' _ => norm_mul_le_of_le (hz l l') (le_refl ‖ξ l'‖)
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re, ← Finset.mul_sum] at h3
  have h4 := mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq (s := .univ) (f := (‖ξ ·‖)))
    (by positivity : 0 ≤ 2 * δ ^ 2 + δ)
  have h5 := mul_le_mul_of_nonneg_right hδt.le (by positivity : 0 ≤ ∑ l, ‖ξ l‖ ^ 2)
  rw [Finset.card_univ] at h4
  rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, star_dotProduct_self,
    smul_eq_mul, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
  linarith [(pow_le_pow_left₀ (norm_nonneg _) h1 2).trans add_sq_le]

theorem gramBound_of_card_lt [Fintype Ω] (hΩ : Fintype.card Ω < Fintype.card ι) {b : ℝ} (hb : 0 < b) :
    GramBound v b := by
  have hK : IsCompact {A : Matrix ι ι ℂ | ∀ l l', A l l' ∈ Metric.closedBall 0 (2 * C * C)} :=
    (isCompact_closedBall _ _).matrix
  obtain ⟨t, ht, hdet⟩ := ((hK.inter_right (t := {A : Matrix ι ι ℂ | A.det = 0})
    (isClosed_eq (by fun_prop) continuous_const)).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun (t : ℝ) (A : Matrix ι ι ℂ) => ‖((t : ℂ) • 1 + A).det‖ < (b / 2) ^ Fintype.card ι)
    fun A hA =>
      ContinuousAt.eventually_lt (Continuous.continuousAt (by fun_prop)) continuousAt_const
        (by simp [show A.det = 0 from hA.2, hb])).exists_gt
  refine h.gramBound ht (half_pos hb) (half_lt_self hb) fun s z => hdet _ ⟨fun l l' => ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, axes_mul]
    refine (norm_sum_le_of_le _ fun ω _ => ?_).trans
      (sum_le_hasSum s (fun ω _ => h.weight_nonneg ω) (h.weights.mul_left (2 * C)))
    exact (norm_mul_le_of_le (Complex.norm_of_nonneg (h.weight_nonneg ω)).le
      (norm_mul_le_of_le (h.norm_le ω z l) ((norm_star _).trans_le (h.norm_le ω z l')))).trans (by simp)
  · by_contra h0
    exact hΩ.not_ge <| (rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (Ne.isUnit h0))).ge.trans <|
      (rank_mul_le_left _ _).trans <| (rank_le_card_width _).trans (Fintype.card_subtype_le _)

theorem gramBound_of_sum_le {t : ℝ} (ht : 0 < t) (hs : ∀ s : Finset Ω,
    ∑ ω ∈ s, Real.log (1 + Fintype.card ι * (2 * C * c ω / t)) ≤ Fintype.card ι) : GramBound v (t * 4) := by
  classical
  refine h.gramBound ht (b := t * 3) (by positivity) (by linarith) fun s z =>
    (norm_det_smul_one_add_le ht _).trans_lt ?_
  rw [mul_pow]
  gcongr
  calc _ ≤ ∏ ω : s, Real.exp (Real.log (1 + Fintype.card ι * (2 * C * c ω / t))) := by
        gcongr with ω
        refine le_trans ?_ (Real.le_exp_log _)
        rw [← mul_div_assoc, ← nsmul_eq_mul]
        gcongr
        refine Finset.sum_le_card_nsmul _ _ _ fun l _ => ?_
        rw [← Real.le_sqrt (norm_nonneg _) (h.weight_nonneg ω)]
        exact (norm_mul_le_of_le (Complex.norm_of_nonneg (Real.sqrt_nonneg _)).le
          (h.norm_le ω z l)).trans_eq (mul_one _)
    _ ≤ Real.exp 1 ^ Fintype.card ι := by
        rw [← Real.exp_sum, Real.exp_one_pow, Real.exp_le_exp]
        exact (s.sum_coe_sort _).trans_le (hs s)
    _ < _ := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_nonneg _) Fintype.card_ne_zero

end IsPatternSeries

theorem log_one_add_mul_le {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : Real.log (1 + m * x) ≤ m * x := by
  simpa using Real.log_le_sub_one_of_pos (x := 1 + m * x) (by positivity)

theorem eventually_sum_log_le {c : Ω → ℝ} (h0 : ∀ ω, 0 ≤ c ω) (hc : Summable c) :
    ∀ᶠ m : ℕ in atTop, ∀ s : Finset Ω, ∑ ω ∈ s, Real.log (1 + m * c ω) ≤ m := by
  let f (m : ℕ) (ω : Ω) := Real.log (1 + m * c ω) / m
  have hf0 (m ω) : 0 ≤ f m ω :=
    div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg m.cast_nonneg (h0 ω)))) m.cast_nonneg
  have hf (m ω) : ‖f m ω‖ ≤ c ω := (abs_of_nonneg (hf0 m ω)).trans_le <|
    div_le_of_le_mul₀ m.cast_nonneg (h0 ω) ((log_one_add_mul_le (h0 ω) m).trans_eq (mul_comm _ _))
  have hlim (ω : Ω) : Tendsto (f · ω) atTop (𝓝 0) := by
    obtain h | h := (h0 ω).eq_or_lt
    · simp [f, ← h]
    refine ((Real.tendsto_pow_log_div_mul_add_atTop (c ω)⁻¹ (-(c ω)⁻¹) 1 (by positivity)).comp
      (tendsto_atTop_add_const_left _ 1 (tendsto_natCast_atTop_atTop.atTop_mul_const h))).congr fun m => ?_
    simp only [f, Function.comp, pow_one]
    congr 1
    field_simp
    ring
  filter_upwards [(tendsto_tsum_of_dominated_convergence hc hlim (.of_forall hf)).eventually_le_const
    (u := 1) (by simp), eventually_gt_atTop 0] with m hm hm0 s
  rw [← div_le_one (by positivity), Finset.sum_div]
  exact ((hc.of_norm_bounded (hf m)).sum_le_tsum s fun ω _ => hf0 m ω).trans hm

end MainClauses.AnabelianReciprocity.Forms.Theta
