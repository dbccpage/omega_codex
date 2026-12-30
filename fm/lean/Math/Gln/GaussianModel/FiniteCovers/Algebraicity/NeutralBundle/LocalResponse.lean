import Gln.GaussianModel.FiniteCovers.Averages.RampFunctions

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Host
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.Motives.RampLaws GaussianFoundations.Places GaussianFoundations.Sheaf MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise
variable {W : Lin} [World W] [Sheaves W] [Places W] {v : W.Place} {a b r : ℝ} {X Y Z : W.Sub Unit} {m m' : W.SubspaceFlag} {S : Set Site} {V : W.Div}
  {F G : W.Sheaf Unit} {T : Finset ℝ}

theorem response_sub_mono₂ (v a) (l : X ≤ Y) (k : m ≤ m') :
    response v a m (ind Y) - response v a m (ind X) ≤ response v a m' (ind Y) - response v a m' (ind X) :=
  le_of_tendsto_of_tendsto' ((tendsto_meanOn_ramp_response_ind ..).sub (tendsto_meanOn_ramp_response_ind ..)) ((tendsto_meanOn_ramp_response_ind ..).sub (tendsto_meanOn_ramp_response_ind ..))
    fun N => meanOn_sub_mono (ramp_le_ramp_of_le k) ((redAt v N).mono l)

theorem response_indicator_supermodular (q : 0 < a) (h : ∀ N, redAt v N (X ⊔ Y) = redAt v N X ⊔ redAt v N Y) (m : W.SubspaceFlag) :
    response v a m (ind X) + response v a m (ind Y) ≤ response v a m (ind (X ⊔ Y)) + response v a m (ind (X ⊓ Y)) := by
  simpa [sumRampPairing_self] using sumRampPairing_supermodular (v := v) (c := 0) (y := m) (z := m) (X := X) (Z := Y) (δ := 0) q (by simp [← h])

theorem localResponse_full (reg : RegularPlace v) (q : 0 < a) (p : 0 < b) (s : m.LawSupportedIn (Icc (-b) b))
    (h : ∀ Δ : ℚ, (0 : ℝ) < Δ → ReductionLE v (Δ * a) (m Δ) X) : m.mean ≤ response v a m (ind X) := by
  rw [← rampPairing_top v a m, response_ind_eq_lenIn_ramp v q p s, response_ind_eq_lenIn_ramp v q p s, lenIn, lenIn]
  have n : 0 < 2 * a * b := by positivity
  have key : rampFlag v (2 * a * b) a m 0 ≤ redAt v _ X ⊔ twistAt v _ (a * b) := by
    have := continuous_twistAt (v := v) n
    refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε => redAt v _ X ⊔ twistAt v (2 * a * b) (a * (b - 2 * ε)))
      ((Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun ε (e : 0 < ε) => ?_)
    have R : 0 < 2 * b + ε := by positivity
    have w (A : (Loc v (2 * a * b)).Sub Unit) (t) : ((2 * b + ε) • ind A).shift (-ε) t = if t + ε ≤ 0 then ⊤ else if t ≤ 2 * b then A else ⊥ := by
      simp [Flag.smul_apply _ R, ind_apply, div_le_iff₀ R]
    refine (add_le_iff.2 (fun σ τ => le_of_le_of_eq ?_ (w (redAt v _ X ⊔ twistAt v _ (a * (b - 2 * ε))) _).symm) 0).trans (by simp [w, -shift_apply, e.not_ge, p.le])
    rw [base_apply n q, map_apply, redMap_apply]
    obtain big | small := le_or_gt b σ
    · rw [twistAt_eq_bot n (by nlinarith), bot_inf_eq]; exact bot_le
    split_ifs with x y
    · exact le_top
    swap
    · simp [(lawSupportedIn_Icc_iff.1 s).2 τ (by linarith)]
    obtain ⟨Δ, l, r⟩ := exists_rat_btwn (sub_lt_self τ e)
    obtain near | far := le_or_gt (a * (b - 2 * ε)) (max 0 (a * σ + 2 * a * b / 2))
    · rw [← twistAt_clamp n (a * σ + _)]
      exact inf_le_of_left_le (le_sup_of_le_right (twistAt_anti (le_min (by nlinarith) near)))
    have k : IsLayer (2 * a * b) (max 0 (a * σ + 2 * a * b / 2)) _ := ⟨le_max_left .., sub_pos.2 far, by nlinarith⟩
    have u := le_max_right 0 (a * σ + 2 * a * b / 2)
    have := ((h Δ (by nlinarith)).mono (s := a * (b - 2 * ε) - max 0 (a * σ + 2 * a * b / 2)) (by nlinarith)).le reg k.pos
    rw [← layerAt_redAt v k, ← layerAt_redAt v k, layerAt_le_iff] at this
    refine le_trans ?_ (by simpa using this)
    rw [inf_comm, ← twistAt_clamp n (a * σ + _), min_eq_right (by nlinarith)]
    exact inf_le_inf_right _ ((redAt v _).mono (m.step_le r.le))
  have := (excess_mono₃ key (le_refl (redAt v _ X))).trans (excess_sup_le₂ ..)
  rw [excess_self₃, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, rk_twistAt_inf_redAt, rk_twistAt v (by positivity) (by nlinarith), show a * b / (2 * a * b) = 1 / 2 by field_simp] at this
  refine mul_le_mul_of_nonneg_left ?_ p.le
  simp only [Lax.map_top, inf_top_eq, show rk (⊤ : W.Sub Unit) = 1 by simp]; linarith

theorem lintegral_sub_law (F : W.Sheaf Unit) (v) (p : 0 ≤ r) : ∫⁻ e, .ofReal r - e ∂law F v = .ofReal (lenTo F v r) := by
  have n : lenTo F v r ≤ r := (lenTo_mono le_top v le_rfl).trans (by simp [lenTo_top v p])
  have := lintegral_sub (μ := law F v) (f := fun _ => .ofReal r) (g := (min · (.ofReal r))) (by fun_prop)
    (by simp [lintegral_min_law F v p]) (.of_forall fun _ => min_le_right ..)
  simp only [min_comm _ (ENNReal.ofReal r), tsub_min] at this
  simp [this, min_comm (ENNReal.ofReal r), lintegral_min_law F v p, ← ENNReal.ofReal_sub r (sub_nonneg.2 n)]

theorem lenTo_inf_mul (o : HasOrder v V r) (l : ideal V ≤ F) (l' : ideal V ≤ G) (x : Bdl X) (y : Bdl Y) (i : On S X) (j : On Sᶜ Y)
    (f : Lies S F) (g : Lies Sᶜ G) :
    lenTo (sheaf (X ⊓ Y) ⊓ F * G) v (r + r) = rk Y * lenTo (sheaf X ⊓ F) v r + rk X * lenTo (sheaf Y ⊓ G) v r := by
  have p := o.nonneg
  have f' := (Lies S).inf (lies_sheaf i) f
  have g' := (Lies _).inf (lies_sheaf j) g
  have one {S X} {F G : W.Sheaf Unit} (i : On S X) (f : Lies S F) (g : Lies Sᶜ G) : sheaf X ⊓ G * F = G * (sheaf X ⊓ F) := by
    rw [inf_comm, inf_comm _ F]; exact (smul_inf_sheaf (Sheaf.Apart.symm ⟨S, f, g⟩) (Sheaf.Apart.symm ⟨S, lies_sheaf i, g⟩)).symm
  rw [sheaf_inf x y, inf_assoc, one j g (by simpa), mul_comm F, one i f g', mul_comm (sheaf Y ⊓ G)]
  let χ := (Ioi (ENNReal.ofReal r))ᶜ.indicator (1 : ℝ≥0∞ → ℝ≥0∞)
  have mχ : Measurable χ := measurable_one.indicator measurableSet_Ioi.compl
  have key {X} {F : W.Sheaf Unit} (l : ideal V ≤ F) (x : Bdl X) : ∫⁻ s, χ s ∂law (sheaf X ⊓ F) v = .ofReal (rk X) ∧
      ∀ᵐ s ∂law (sheaf X ⊓ F) v, .ofReal r < s → .ofReal r + .ofReal r ≤ s := by
    have big {t} (h : r ≤ t) : law (sheaf X ⊓ F) v (Ioi (.ofReal t)) = .ofReal (1 - rk X) := by rw [← tail_deep o l x h, tail, ofReal_measureReal]
    have k := le_add_of_nonneg_right (a := r) p
    refine ⟨?_, (ae_eq_of_subset_of_measure_ge (Ioi_subset_Ioi (ENNReal.ofReal_le_ofReal k)) ((big le_rfl).trans (big k).symm).le
      measurableSet_Ioi.nullMeasurableSet (measure_ne_top _ _)).mono fun s e h => ENNReal.ofReal_add p p ▸ le_of_lt (e.mpr h)⟩
    rw [lintegral_indicator_one measurableSet_Ioi.compl, ← ofReal_measureReal, measureReal_compl measurableSet_Ioi, ← tail, tail_deep o l x le_rfl]; simp
  have n (H : W.Sheaf Unit) {t} (p : 0 ≤ t) : 0 ≤ lenTo H v t := by simpa using lenTo_mono (le_refl H) v p
  have := lintegral_sub_law ((sheaf X ⊓ F) * (sheaf Y ⊓ G)) v (add_nonneg p p)
  rw [law_mul ⟨S, f', g'⟩, Measure.lintegral_conv (by fun_prop), ENNReal.ofReal_add p p, lintegral_congr_ae ((key l x).2.mono fun s a =>
    lintegral_congr_ae (g := fun t => χ t * (.ofReal r - s) + χ s * (.ofReal r - t)) ((key l' y).2.mono fun t b => ?_))] at this
  · simp (disch := fun_prop) only [lintegral_add_left, lintegral_mul_const, lintegral_const_mul, (key l x).1, (key l' y).1, lintegral_sub_law _ v p] at this
    replace := congrArg ENNReal.toReal this
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at this
    simpa [n, p, add_nonneg p p] using this.symm
  · obtain h | h := lt_or_ge (.ofReal r) s
    · simp [χ, h.not_ge, tsub_eq_zero_of_le h.le, tsub_eq_zero_of_le (le_add_right (a h))]
    obtain k | k := lt_or_ge (.ofReal r) t
    · simp [χ, k.not_ge, tsub_eq_zero_of_le k.le, tsub_eq_zero_of_le (le_add_left (b k))]
    have c {s} (h : s ≤ ENNReal.ofReal r) := ENNReal.cancel_of_ne (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
    simp [χ, h, k, (c h).tsub_add_tsub_comm (c k) h k]

theorem response_sup_add_inf_le_of_add (o : HasOrder v V a) (q : 0 < a) (h : Fits T b m) (k : Fits T b m') (s : m.In (On S ·)) (t : m'.In (On Sᶜ ·))
    (x : Bdl X) (y : Bdl Y) (i : On S X) (j : On Sᶜ Y) :
    response v a (m + m') (ind (X ⊓ Y)) = rk Y * response v a m (ind X) + rk X * response v a m' (ind Y) ∧
    response v a (m + m') (ind (X ⊔ Y)) + response v a (m + m') (ind (X ⊓ Y)) ≤ response v a (m + m') (ind X) + response v a (m + m') (ind Y) := by
  have p := h.pos
  have o' := o.smul (add_pos p p).le
  have f := lies_rampSheaf (V := V) (T := T) (c := b) s
  have g := lies_rampSheaf (V := V) (T := T) (c := b) t
  have l := h.ideal_le (c := b) o.effective le_rfl
  have l' := k.ideal_le (c := b) o.effective le_rfl
  have A {X Y} (x : Bdl X) (y : Bdl Y) (i j) := lenTo_inf_mul o' l l' x y i j f g
  have B {X} (x : Bdl X) := (h.add k).lenTo_eq o x
  have le := rampSheaf_mul_le o.effective h k s t le_rfl le_rfl
  have lo := (ideal_add o'.effective o'.effective).trans_le ((Sheaf.Apart.mul_le_mul_left ⟨univ, by simp⟩ l).trans (Sheaf.Apart.mul_le_mul_right ⟨S, f, g⟩ l'))
  have n : 0 < (b + b) * a + (b + b) * a := by positivity
  have D {F X} := lenTo_deep (F := F) (X := X) (o'.add o') n (k := le_rfl)
  rw [add_mul (b + b)] at B
  have e := eq_of_le_of_rk_le ((imAt v ((b + b) * a + (b + b) * a)).mono le) <| le_of_mul_le_mul_left (by
    have u := A Bdl.top Bdl.top (On S).top (On _).top
    have w := B Bdl.top
    rw [inf_idem, D lo Bdl.top, h.lenTo_eq o Bdl.top, k.lenTo_eq o Bdl.top] at u
    rw [D (lo.trans le) Bdl.top] at w
    simp only [Lax.map_top, inf_top_eq, rampPairing_top, mean_add, show rk (⊤ : W.Sub Unit) = 1 by simp] at u w
    linarith) n
  replace B {X} (x : Bdl X) := (D lo x).trans (e ▸ (D (lo.trans le) x).symm.trans (B x))
  refine ⟨mul_left_cancel₀ q.ne' ?_, le_of_mul_le_mul_left ?_ q⟩
  · have u := A x y i j
    rw [B (Bdl.inf x y), h.lenTo_eq o x, k.lenTo_eq o y, Indep.rk_inf ⟨S, i, j⟩] at u
    linarith
  · have u := (add_le_add (lenTo_mono (SlidingFunctions.Averages.mul_inf_sup f g x y i j) v le_rfl) le_rfl).trans
      (lenTo_sup_add_inf _ _ v ((b + b) * a + (b + b) * a))
    rw [← inf_inf_distrib_right, ← sheaf_inf x y, B x, B y, B (Bdl.inf x y), B (Bdl.sup x y), eq_sub_of_add_eq (rk_sup_add_inf X Y)] at u
    linarith

theorem response_cylinder_eq (reg : RegularPlace v) (q : 0 < a) (h : m.Simple) (k : m'.Simple) (s : m.In (On S ·)) (t : m'.In (On Sᶜ ·))
    (x : Bdl X) (y : Bdl Y) (z : Bdl Z) (i : On S X) (j : On S Y) (o : On Sᶜ Z) (l : X ≤ Y) :
    response v a (m + m') (ind (X ⊔ Y ⊓ Z)) = (1 - rk Z) * response v a m (ind X) + rk Z * response v a m (ind Y) + rk X * m'.mean +
      (rk Y - rk X) * response v a m' (ind Z) := by
  obtain ⟨V, ord⟩ := reg.exists_order q.le
  obtain ⟨T, b, f⟩ := exists_fits (A := {m, m'}) (by simp) (by simp [h, k])
  have A {X} (x : Bdl X) (i) := response_sup_add_inf_le_of_add ord q (f m (by simp)) (f m' (by simp)) s t x z i o
  have e : X ⊓ (Y ⊓ Z) = X ⊓ Z := by order
  have e' : X ⊔ Y ⊓ Z ⊔ Z = X ⊔ Z := by order
  have u := response_indicator_supermodular (v := v) (X := X) (Y := Y ⊓ Z) q (fun N => redAt_sup_iff.2 (by
    have := (redAt v N).mono l
    rw [e, redAt_inf_indep ⟨S, i, o⟩, redAt_inf_indep ⟨S, j, o⟩]; order)) (m + m')
  have w := response_indicator_supermodular (v := v) (X := X ⊔ Y ⊓ Z) (Y := Z) q (fun N => le_antisymm (by
    rw [e', redAt_sup_indep ⟨S, i, o⟩]; exact sup_le_sup_right ((redAt v N).mono le_sup_left) _) ((redAt v N).sup_le ..)) (m + m')
  rw [e] at u
  rw [e', show (X ⊔ Y ⊓ Z) ⊓ Z = Y ⊓ Z by order] at w
  have c := rampPairing_add_disjoint_left v a (z := ind X) s (fun t => by rw [ind_apply]; split_ifs <;> in_class) t
  rw [mean_ind] at c
  linarith [(A x i).1, (A x i).2, (A y j).1]

end FiniteCoverTheory.DivisibilityMarkings.Host
