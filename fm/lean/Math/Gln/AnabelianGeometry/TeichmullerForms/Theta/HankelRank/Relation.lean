import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.Limits

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta
open MeasureTheory Filter Topology Nil Real Transfer

variable {p : ℕ} [Fact p.Prime] {U ι J : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]
  [Fintype ι] [DecidableEq ι]

section bounds
variable {κ : Type} [Fintype κ] [DecidableEq κ] (w : AbsoluteValue Qbar ℝ) {v : (κ → ι) → κ → ι → Qbar}
  (B : (κ → ι) → κ → ℝ) (hv : ∀ k n l, w (v k n l) ≤ exp (B k n))
include hv

theorem abs_tensorDet_term_le (e : Equiv.Perm (κ → ι)) :
    w (Equiv.Perm.sign e • ∏ k, ∏ n, v k n (e k n)) ≤ exp (∑ k, ∑ n, B k n) := by
  simp only [AbsoluteValue.map_units_int_smul, map_prod, exp_sum]
  gcongr
  exact hv _ _ _

theorem abs_tensorDet_le_of_isNonarchimedean (hw : IsNonarchimedean w) :
    w (tensorDet v) ≤ exp (∑ k, ∑ n, B k n) := by
  rw [tensorDet, Matrix.det_apply]
  exact Finset.sum_induction _ (w · ≤ _) (fun a b ha hb => (hw a b).trans (max_le ha hb))
    (by simp [exp_nonneg]) fun e _ => abs_tensorDet_term_le w B hv e

theorem abs_tensorDet_le : w (tensorDet v) ≤
    exp (∑ k, ∑ n, B k n + (Fintype.card κ * Fintype.card (κ → ι) : ℕ) * log (Fintype.card ι)) := by
  rw [tensorDet, Matrix.det_apply]
  refine (w.sum_le _ _).trans <|
    (Finset.sum_le_card_nsmul _ _ _ fun e _ => abs_tensorDet_term_le w B hv e).trans ?_
  rw [nsmul_eq_mul', exp_add, ← log_pow, Finset.card_univ, Fintype.card_perm, pow_mul]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_exp_log _)) (exp_nonneg _)
  rw [Fintype.card_fun]
  exact_mod_cast Nat.factorial_le_pow _

end bounds

def arrayDet (h : ι → U → Qbar) (j : ι → J) (I : ℕ) (z : (Fin I × Fin I → ι) → ArraySpace U J I) : Qbar :=
  tensorDet fun k n l => h l (arrayPoint n (j l) (z k))

variable (ι) in
def arrayDegree (I : ℕ) : ℕ := Fintype.card (Fin I × Fin I) * Fintype.card (Fin I × Fin I → ι)

omit [DecidableEq ι] in
theorem sum_sum_const (I : ℕ) (c : ℝ) :
    ∑ _k : Fin I × Fin I → ι, ∑ _n : Fin I × Fin I, c = arrayDegree ι I * c := by
  simp [arrayDegree]
  ring

omit [DecidableEq ι] in
theorem eventually_arrayDegree_pos [Nonempty ι] : ∀ᶠ I in atTop, 0 < arrayDegree ι I :=
  (eventually_gt_atTop 0).mono fun _ h => Nat.mul_pos (by simpa using h.ne') Fintype.card_pos

def ArrayDetLE (h : ι → U → Qbar) (j : ι → J) (σ : Embedding) (d : ℝ) : Prop :=
  ∀ᶠ I in atTop, ∀ᶠ z in conull _, ‖σ (arrayDet h j I z)‖ ≤ exp (arrayDegree ι I * d)

variable [Fintype J] {h : ι → U → Qbar} {j : ι → J}

theorem GramBound.arrayDetLE [Nonempty ι] {σ : Embedding} {g : ι → U → ℂ} {b d : ℝ}
    (hb : GramBound (arrayVector g j) b) (hg : ∀ l, HasNilLimit p σ (h l) (g l)) (h0 : 0 ≤ b)
    (hd : b < exp d ^ 2) : ArrayDetLE h j σ d := by
  filter_upwards [hb, eventually_arrayDegree_pos (ι := ι)] with I hb hI
  have hlim : HasNilLimit p σ (arrayDet h j I)
      fun z => tensorDet fun k n l => g l (arrayPoint n (j l) (z k)) := by
    unfold arrayDet
    simp only [tensorDet, Matrix.det_apply']
    exact .sum _ fun e => ((HasNilLimit.const p σ _).congr fun _ => map_intCast _ _).mul <|
      .prod _ fun k => .prod _ fun n => ((hg _).array n _).comp
        (LinearMap.proj k : (_ → ArraySpace U J I) →ₗ[ℚ_[p]] _) (Function.surjective_eval k)
  have : √(b ^ arrayDegree ι I) < exp (arrayDegree ι I * d) := by
    rw [sqrt_lt' (exp_pos _), exp_nat_mul, pow_right_comm]
    exact pow_lt_pow_left₀ hd h0 hI.ne'
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.1 hlim.2).eventually_le_const (sub_pos.2 this)]
    with z hz
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hz (le_sqrt_of_sq_le (hb z))).trans_eq
    (sub_add_cancel _ _))

variable [FiniteDimensional ℚ_[p] U]

theorem eventually_lt_measure_arrayDet (hh : ∀ l, IsFraction p (h l)) {d : Embedding → ℝ}
    (hd : Measurable d) {t : ℝ} (ht : t < volume.real {σ | ArrayDetLE h j σ (d σ)}) :
    ∀ᶠ I in atTop, ∀ᶠ z in conull _,
      t < volume.real {σ : Embedding | ‖σ (arrayDet h j I z)‖ ≤ exp (arrayDegree ι I * d σ)} := by
  filter_upwards [eventually_lt_measure ht] with I hI
  have : IsFraction p (arrayDet h j I) := .det fun μ k => .prod fun n _ =>
    ((hh _).array n _).comp (LinearMap.proj k : (_ → ArraySpace U J I) →ₗ[ℚ_[p]] _)
  exact this.eventually_lt_measure (P := fun σ a => ‖σ a‖ ≤ exp (arrayDegree ι I * d σ))
    (fun a => measurableSet_le (by fun_prop) (by fun_prop)) hI

theorem hasRelation_of_height_le [Nonempty ι] (hh : ∀ l, IsFraction p (h l)) {H t : ℝ} (ht : 0 < t)
    (hH : ∀ᶠ I in atTop, ∀ᶠ z in conull _, height (arrayDet h j I z) ≤ arrayDegree ι I * H)
    (hσ : H / t < volume.real {σ | ArrayDetLE h j σ (-t)}) : HasRelation h j := by
  obtain ⟨I, hH, hσ, hI⟩ := (hH.and ((eventually_lt_measure_arrayDet hh measurable_const hσ).and
    (eventually_arrayDegree_pos (ι := ι)))).exists
  refine ⟨I, IsFraction.exists_relation_of_det (fun μ : Fin I × Fin I → ι =>
    .prod fun n _ => (hh (μ n)).array n (j (μ n))) (Eventually.frequently ?_)⟩
  filter_upwards [hH, hσ] with z hH hσ
  by_contra (h0 : arrayDet h j I z ≠ 0)
  have := (mul_measure_le_height h0 (arrayDegree ι I * t)).trans hH
  rw [mul_assoc, ← mul_neg] at this
  exact ((div_lt_iff₀' ht).1 hσ).not_ge (le_of_mul_le_mul_left this (Nat.cast_pos.2 hI))

theorem exists_pos_div_lt (H : ℝ) {a : ℝ} (ha : 0 < a) : ∃ t > 0, H / t < a :=
  ((eventually_gt_atTop 0).and ((tendsto_const_nhds.div_atTop tendsto_id).eventually_lt_const ha)).exists

theorem hasRelation_of_card_lt [Nonempty ι] (hh : ∀ l, IsFraction p (h l)) (j : ι → J)
    (hσ : ∃ᵐ σ, ∃ (S : Finset (Curvature p U)) (G : Curvature p U → ι → U → ℂ),
      S.card < Fintype.card ι ∧ (∀ ω ∈ S, ∀ l, IsNilsequence ω (G ω l)) ∧
        ∀ l, HasNilLimit p σ (h l) fun y => ∑ ω ∈ S, G ω l y) : HasRelation h j := by
  choose H hH using fun l => (hh l).exists_height_le
  obtain ⟨t, ht, hlt⟩ := exists_pos_div_lt (∑ l, H l + log (Fintype.card ι))
    (ENNReal.toReal_pos (frequently_ae_iff.1 hσ) (measure_ne_top _ _))
  refine hasRelation_of_height_le hh ht (.of_forall fun I => .of_forall fun z => ?_)
    (hlt.trans_le (measureReal_mono ?_))
  · let B (w : Place) (k n) := ∑ l, log⁺ (w.abs (h l (arrayPoint n (j l) (z k))))
    have hB (w : Place) (k n l) : w.abs (h l (arrayPoint n (j l) (z k))) ≤ exp (B w k n) :=
      (le_exp_posLog _).trans <| exp_le_exp.2 <| Finset.single_le_sum
        (f := fun l => log⁺ (w.abs (h l (arrayPoint n (j l) (z k))))) (fun _ _ => posLog_nonneg)
        (Finset.mem_univ l)
    have hi (k n) : Integrable (B · k n) := integrable_finsetSum _ fun _ _ => integrable_posLog_abs _
    have hi' (k) := integrable_finsetSum .univ fun n _ => hi k n
    refine (height_le_add (integrable_finsetSum .univ fun k _ => hi' k)
      (fun _ => Fintype.sum_nonneg fun _ => Fintype.sum_nonneg fun _ => Fintype.sum_nonneg
        fun _ => posLog_nonneg) (integrable_const (arrayDegree ι I * log (Fintype.card ι)))
      (fun _ => mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))
      (.of_forall fun w hw => abs_tensorDet_le_of_isNonarchimedean _ _ (hB w) (isNonarchimedean_abs hw))
      (.of_forall fun σ => abs_tensorDet_le _ _ (hB σ.place))).trans ?_
    rw [integral_const, probReal_univ, one_smul, mul_add, ← sum_sum_const I (∑ l, H l),
      integral_finsetSum _ fun k _ => hi' k]
    gcongr with k
    rw [integral_finsetSum _ fun n _ => hi k n]
    gcongr with n
    exact (integral_finsetSum _ fun _ _ => integrable_posLog_abs _).trans_le
      (Finset.sum_le_sum fun l _ => hH l _)
  · rintro σ ⟨S, G, hS, hG, hg⟩
    choose c hc using fun a : S × ι => (hG a.1 a.1.2 a.2).bounded
    obtain ⟨u, hu⟩ := exists_isPatternSeries (fun ω : S => hG ω ω.2) (fun _ => norm_nonneg c)
      (hasSum_fintype _) (fun ω l y => (hc (ω, l) y).trans (le_of_abs_le (norm_le_pi_norm c _)))
      (fun l y => S.hasSum (G · l y)) j
    have : 0 < exp (-t) ^ 2 := by positivity
    exact (hu.gramBound_of_card_lt (by simpa) (half_pos this)).arrayDetLE hg (half_pos this).le
      (half_lt_self this)

theorem IsMoment.exists_arrayDetLE {h : U → Qbar} (hh : IsMoment p h) :
    ∃ d : Embedding → ℝ, Measurable d ∧ Integrable d ∧ 0 ≤ d ∧ ∀ᵐ σ,
      (∀ m, ArrayDetLE (fun _ : Fin (m + 1) => h) id σ (d σ)) ∧
        ∀ t, ∀ᶠ m in atTop, ArrayDetLE (fun _ : Fin (m + 1) => h) id σ t := by
  obtain ⟨a, ha, hs⟩ := hh.exists_sum_supNorm_le
  obtain ⟨a', hm, he⟩ := ha.aemeasurable
  refine ⟨fun σ => |a' σ| + log 4, by fun_prop, (ha.congr he).abs.add (integrable_const _),
    fun σ => by positivity, ?_⟩
  filter_upwards [hs, he, hh.ae_isAlmostNil] with σ hs he hσ
  let c (ω : Curvature p U) := Nil.supNorm (component ω fun y => σ (h y))
  have hc (ω y) : ‖component ω (fun y => σ (h y)) y‖ ≤ c ω :=
    le_ciSup ((isNilsequence_component ω _).bounded.imp fun _ => Set.forall_mem_range.2) y
  have h0 (ω) : 0 ≤ c ω := (norm_nonneg _).trans (hc ω 0)
  obtain ⟨C, hC⟩ := summable_of_sum_le h0 hs
  have hC0 := hC.nonneg h0
  have hw (d ω) : 0 ≤ 2 * C * c ω / (exp d ^ 2 / 8) := by have := h0 ω; positivity
  have hsum (d) := (hC.mul_left (2 * C)).div_const (exp d ^ 2 / 8)
  have key (m : ℕ) (d : ℝ) (hd : ∀ s : Finset _,
      ∑ ω ∈ s, log (1 + (m + 1 : ℕ) * (2 * C * c ω / (exp d ^ 2 / 8))) ≤ (m + 1 : ℕ)) :
      ArrayDetLE (fun _ : Fin (m + 1) => h) id σ d := by
    obtain ⟨u, hu⟩ := exists_isPatternSeries (ι := Fin (m + 1))
      (fun (ω : Curvature p U) _ => isNilsequence_component ω _) h0 hC (fun ω _ => hc ω)
      (fun _ => hσ.hasSum_component ⟨C, hC⟩) id
    exact (hu.gramBound_of_sum_le (t := exp d ^ 2 / 8) (by positivity) (by rwa [Fintype.card_fin])
      ).arrayDetLE (fun _ => hasNilLimit_nilPart hσ) (by positivity) (by linarith [pow_pos (exp_pos d) 2])
  refine ⟨fun m => key m _ fun s => ?_, fun t => ((tendsto_add_atTop_nat 1).eventually
    (eventually_sum_log_le (hw t) (hsum t).summable)).mono fun m => key m t⟩
  refine (Finset.sum_le_sum fun ω _ => log_one_add_mul_le (hw _ ω) _).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_of_le_one_right (Nat.cast_nonneg _) ((sum_le_hasSum s (fun ω _ => hw _ ω) (hsum _)).trans ?_)
  have : C ≤ exp |a' σ| := (hasSum_le_of_sum_le hC hs).trans (exp_le_exp.2 (he.trans_le (le_abs_self _)))
  rw [div_le_one (by positivity), exp_add, exp_log four_pos]
  nlinarith

theorem IsMoment.exists_hasRelation {h : U → Qbar} (hh : IsMoment p h) :
    ∃ m, HasRelation (fun _ : Fin (m + 1) => h) id := by
  obtain ⟨c, hc, hc0, hw⟩ := hh.height.exists_nonneg
  obtain ⟨d, hdm, hd, hd0, hσ⟩ := hh.exists_arrayDetLE
  have hone {P : Embedding → Prop} (h : ∀ᵐ σ, P σ) : 1 = volume.real {σ | P σ} :=
    ((measureReal_congr (eventuallyEqSet_univ.2 h)).trans probReal_univ).symm
  obtain ⟨t, ht, hlt⟩ := exists_pos_div_lt ((∫ w, c w) + ((∫ σ, d σ) + 1)) one_pos
  obtain ⟨m, hm⟩ := (eventually_lt_measure (hlt.trans_eq (hone (hσ.mono fun _ h => h.2 (-t))))).exists
  refine ⟨m, hasRelation_of_height_le (fun _ => hh.isFraction) ht ?_ hm⟩
  let L := log (Fintype.card (Fin (m + 1)))
  have hL : 0 ≤ L := log_natCast_nonneg _
  obtain ⟨δ, hδ, hδL⟩ := exists_pos_mul_lt one_pos L
  filter_upwards [eventually_lt_measure_arrayDet (fun _ => hh.isFraction) hdm
    ((sub_lt_self 1 hδ).trans_eq (hone (hσ.mono fun _ h => h.1 m)))] with I hI
  filter_upwards [hI] with z hz
  set N : ℝ := (arrayDegree (Fin (m + 1)) I : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  set E := {σ : Embedding | ‖σ (arrayDet (fun _ => h) id I z)‖ ≤ exp (N * d σ)}
  have hE : MeasurableSet E := measurableSet_le (by fun_prop) (by fun_prop)
  have hi := (integrable_const (μ := volume) L).indicator hE.compl
  refine (height_le_add (hc.const_mul N) (fun w => mul_nonneg hN (hc0 w)) ((hd.fun_add hi).const_mul N)
    (fun σ => mul_nonneg hN (add_nonneg (hd0 σ) (Set.indicator_nonneg (fun _ _ => hL) σ)))
    (hw.mono fun w h hw => ?_) ((Embedding.ae_place hw).mono fun σ h => ?_)).trans ?_
  · rw [← sum_sum_const]
    exact abs_tensorDet_le_of_isNonarchimedean _ _ (fun _ _ _ => h _) (isNonarchimedean_abs hw)
  · by_cases hσ : σ ∈ E
    · exact le_trans hσ (by simpa [hσ] using mul_nonneg hN (hc0 σ.place))
    refine (abs_tensorDet_le σ.place.abs (fun _ _ => c σ.place) fun _ _ _ => h _).trans ?_
    rw [sum_sum_const, Set.indicator_of_mem (Set.mem_compl hσ), exp_le_exp]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hd0 σ)) hN)
  · rw [integral_const_mul, integral_const_mul, ← mul_add, integral_add hd hi,
      integral_indicator_const _ hE.compl, probReal_compl_eq_one_sub hE, smul_eq_mul]
    gcongr
    nlinarith

end MainClauses.AnabelianReciprocity.Forms.Theta
