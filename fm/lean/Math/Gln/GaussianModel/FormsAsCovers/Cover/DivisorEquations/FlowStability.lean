import Gln.GaussianModel.FormsAsCovers.Cover.DivisorEquations.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.OrdinaryPrimesClosedOrbits
import Gln.GaussianModel.FormsAsCovers.Period.Places.Transfer

noncomputable section

namespace FormsAsCovers.Graph.Base.Moves
open GaussianFoundations Lin.Sub Sheaf Places Graphs MeasureTheory Filter Topology

variable {L : Lin} [World L] [Sheaves L] [Places L] {P : Class L} {σ : PartialRankEmbedding P L} {J J' A A' : L.Place → ℝ}

theorem congr (h : Moves σ J J') (e : J =ᵐ[volume] A) (e' : J' =ᵐ[volume] A') : Moves σ A A' :=
  let ⟨_, _, a, t, t'⟩ := h; ⟨_, _, a, t.congr e, t'.congr e'⟩

theorem closed {s t : ℝ} (i : Integrable J) (p : 0 ≤ᵐ[volume] J) (s0 : 0 ≤ s) (t0 : 0 ≤ t) (C : ℝ)
    (h : ∀ᶠ ε in 𝓝[>] 0, ∃ A A', Moves σ A A' ∧ ∫ v, |s * J v - A v| ≤ s * (C * ε) ∧ ∫ v, |t * J v - A' v| ≤ t * (C * ε)) : Moves σ (s • J) (t • J) := by
  have (n : ℕ) : ∃ I I', Twin σ I I' ∧ err (s • J) I ≤ 3 * (1 / (n + 1)) ∧ err (t • J) I' ≤ 3 * (1 / (n + 1)) := by
    have e := Nat.one_div_pos_of_nat (α := ℝ) (n := n)
    have small (s : ℝ) : ∀ᶠ ε in 𝓝[>] 0, s * (C * ε) ≤ 1 / (n + 1) :=
      nhdsWithin_le_nhds ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const e)
    obtain ⟨ε, ⟨A, A', ⟨I, I', a, u, u'⟩, l, l'⟩, x, y⟩ := (h.and ((small s).and (small t))).exists
    obtain ⟨m, b, b'⟩ := ((u.err.eventually_le_const e).and (u'.err.eventually_le_const e)).exists
    exact ⟨_, _, a m, (err_le (i.smul s) u.1 _).trans (by dsimp; linarith), (err_le (i.smul t) u'.1 _).trans (by dsimp; linarith)⟩
  choose I I' a l l' using this
  have z := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 3
  rw [mul_zero] at z
  exact ⟨I, I', a, tendsTo_iff_err.2 ⟨i.smul s, p.mono fun _ => mul_nonneg s0, squeeze_zero (by simp) l z⟩,
    tendsTo_iff_err.2 ⟨i.smul t, p.mono fun _ => mul_nonneg t0, squeeze_zero (by simp) l' z⟩⟩

end FormsAsCovers.Graph.Base.Moves

namespace FormsAsCovers.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Sheaf Places Graphs Rules Filter Topology MeasureTheory FormsAsCovers.Powers FormsAsCovers.Powers.Bands
open Grand (Arith thetaCode frob HasField Fld legField matrices embeddingInAlgebraicClosure₂ Auto intClosure)
open Graph.Base (Moves Stretches HasZeros)

variable {L L' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Realisation N L'}
  {J J' : L'.Place → ℝ} {s : ℝ} {P P' C : Z → ℝ}

@[simp] theorem exp_flowAt (t) : Z.exp (flowAt N t) = Real.exp t := congrArg Real.exp (exists_central N t).choose_spec.1

theorem commute_flowAt (t u) : Commute (flowAt N t) u := (exists_central N t).choose_spec.2.1 u

theorem act_flowAt (t) {ι : Type} [Finite ι] {X : L.Sub ι} : N.field X → N.act (flowAt N t) X = frob L t X := (exists_central N t).choose_spec.2.2

@[simp] theorem flowAt_zero : flowAt N 0 = 1 :=
  N.faithful _ (exists_central N 0).choose_spec.1 fun _ _ _ m => (act_flowAt 0 m).trans ((Grand.closedFlow L).zero ((Grand.exists_act_frob N 0).1 m))

variable (R) in
theorem stretches (z : Z) : Stretches ((R.curve.tr z).restrict (inf_le_left (b := Bdl))) (Z.exp z) :=
  ⟨Graph.Base.isShift_tr _ z, Z.exp_pos z, fun h => (Tied.bundle_translate_and_height h.1 h.2 z).2⟩

namespace Stable

theorem zero : Stable R 0 := fun _ _ _ => by simpa using ⟨_, _, fun _ => .top, Vanishing.top_zero, Vanishing.top_zero⟩

theorem add (h : Stable R J) (k : Stable R J') : Stable R (J + J') := fun t _ p => by simpa only [smul_add] using (stretches R _).add (h t p) (k t p)

theorem smul (h : Stable R J) (p : 0 ≤ s) : Stable R (s • J) := fun t _ q => by simpa only [smul_smul, mul_assoc] using h t (mul_nonneg q p)

theorem inf (h : Stable R J) (k : Stable R J') : Stable R (J ⊓ J') := fun t _ p => by
  obtain ⟨⟨_, _, a, u, u'⟩, _, _, b, w, w'⟩ := And.intro (h t p) (k t p)
  exact Moves.congr ⟨_, _, fun n => (a n).sup (stretches R _).1 (b n), u.sup w, u'.sup w'⟩ (.of_forall fun _ => (mul_min_of_nonneg _ _ p).symm)
    (.of_forall fun _ => (mul_min_of_nonneg _ _ (by positivity)).symm)

theorem congr (h : Stable R J) (e : J =ᵐ[volume] J') : Stable R J' := fun t _ p => Moves.congr (h t p) (e.const_smul _) (e.const_smul _)

theorem carries (h : Stable R J) (t) : Carries R.curve (flowAt N t) J (Real.exp t • J) := by simpa using h t zero_le_one

theorem regular (h : Stable R J) : R.curve.Regular J :=
  let ⟨I, _, a, t, _⟩ := h.carries 0
  ⟨I, fun n => let ⟨_, _, X, f, x, e, _⟩ := a n; ⟨_, _, X, f, R.curve.reg_of_alg x.1, x.2, e⟩, t⟩

theorem integrable (h : Stable R J) : Integrable J := h.regular.integrable

theorem nonneg (h : Stable R J) : 0 ≤ᵐ[volume] J := h.regular.nonneg

theorem divisible (h : Stable R J) : Motives.GaloisCurveConstruction.Divisible J := fun _ p => (h.smul p).regular.imp fun _ => And.right

end Stable

theorem stable_of_zeros {V : L.Div} (p : 0 ≤ V)
    (h : 0 < ddeg V → ∀ ε > 0, ∃ x : Auto L, N.field x.1.graph ∧ ∀ t, HasZeros ε (Real.exp t • V) (Graph.Base.flow t x)) : Stable R (order (R.ext.div V)) := by
  have q := R.ext.div_nonneg p
  obtain d | d := (divisor_degree_nonneg p).eq_or_lt
  · exact Stable.zero.congr ((integral_eq_zero_iff_of_nonneg (order_nonneg _) (integrable_order _)).1 ((integral_order q).trans ((R.ext.divisorDegree_div V).trans d.symm))).symm
  intro t s s0
  obtain rfl | pos := s0.eq_or_lt
  · simpa using Stable.zero (R := R) t s0
  obtain ⟨s, rfl⟩ : ∃ r, Real.exp r = s := ⟨_, Real.exp_log pos⟩
  refine Moves.closed (integrable_order _) (.of_forall (order_nonneg _)) s0 (by positivity) (36 * ddeg (R.ext.div V)) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 16 by simp)] with ε e
  obtain ⟨x, m, z⟩ := h d ε e.1
  obtain ⟨B, b, near⟩ := Period.Fast.exists_subbundle_dist_lt₂ m e.1
  have le := (Grand.exists_act_frob N 0).1
  have alg := R.alg b.1
  have bdl (z) := (Tied.bundle_translate_and_height alg (R.ext.bdl_iff.2 b.2) z).1
  have key (r) : sheafCorank ((sheaf (R.curve.tr (flowAt N r) (R.ext B))).map .snd) < 1 / 2 ∧
      ∫ v, |Real.exp r * order (R.ext.div V) v - quantile ((sheaf (R.curve.tr (flowAt N r) (R.ext B))).map .snd) (1 / 2) v| ≤
        Real.exp r * (36 * ddeg (R.ext.div V) * ε) := by
    have k := (z r).map R.ext
    rw [map_smul] at k
    refine (k.median (smul_div_nonneg (Real.exp_nonneg r) q) e.2.le (bdl _) ?_).imp_right fun l => le_trans (integral_congr_ae ?_).le (l.trans_eq (by simp; ring))
    · rw [R.tr_ext b.1, act_flowAt r b.1, Auto.graph_hom, R.ext.dist_eq, Graph.Base.graph_flow (le m), (frob L r).dist_eq (le b.1) (le m), dist_comm]; exact near.le
    · filter_upwards [order_smul q (Real.exp_nonneg r)] with v e; rw [e, abs_sub_comm]
  have eq : R.curve.tr (flowAt N t) (R.curve.tr (flowAt N s) (R.ext B)) = R.curve.tr (flowAt N (t + s)) (R.ext B) := by
    rw [R.tr_ext b.1, R.tr_ext (N.act.mem _ b.1), R.tr_ext b.1, act_flowAt t (N.act.mem _ b.1), act_flowAt _ b.1, act_flowAt _ b.1]
    exact congrArg (R.ext ·) ((Grand.closedFlow L).add t s (le b.1)).symm
  rw [← Real.exp_add]
  exact ⟨_, _, (stretches R _).quantile ⟨_, _, _, .snd, ⟨R.curve.alg_tr _ alg, bdl _⟩, rfl, congrArg (fun X => (sheaf X).map .snd) eq⟩ (key s).1 (key _).1,
    (key s).2, (key _).2⟩

variable (R) in
theorem stable_number {n : ℕ} [HasField n] (le : legField L n ≤ N.field) {a : (Fld n)ˣ} (h : Graph.Base.IsRound a.1) :
    Stable R (order (R.ext.div (-(matrices L).size (embeddingInAlgebraicClosure₂ n a) ⊔ 0))) ∧ Stable R (order (R.ext.div ((matrices L).size (embeddingInAlgebraicClosure₂ n a) ⊔ 0))) := by
  have k (r) (p : 0 < r) := Graph.Base.hasDivisor_numAt (W := matrices L) (embeddingInAlgebraicClosure₂ n) a.ne_zero h p
  have key {z : ℝ → Auto L} {E E'} (p : 0 ≤ E) (k : ∀ r > 0, Graph.Base.HasDivisor (z r) (r • E) (r • E'))
      (ex : ∀ ε > 0, ∃ x : Auto L, legField L n x.1.graph ∧ ∀ t, Graph.Base.NearAt z ε 1 t x) : Stable R (order (R.ext.div E)) :=
    stable_of_zeros p fun d ε e => (ex (min (ε / 7) (ε / 7 * ddeg E)) (by positivity)).imp fun x h =>
      ⟨le h.1, fun t => by simpa [mul_div_cancel₀] using (h.2 t).hasZeros one_pos k le_rfl⟩
  refine ⟨key le_sup_right k fun _ => Graph.Base.exists_imitation h, key le_sup_right (fun r p => (k r p).inv) fun ε e => ?_⟩
  obtain ⟨x, m, near⟩ := Graph.Base.exists_imitation (L := L) h e
  exact ⟨x⁻¹, Auto.inv_mem m, fun t => (near t).inv (k _ (by positivity)).scalar (Grand.legField_le_closure L n m)⟩

open GaussianFoundations.Crossings GaussianFoundations.Cross

theorem quantile_cross {σ : Z} (central : ∀ u, Commute σ u) (w : Zeros.Within {1}ᶜ P) (w' : Zeros.Within {1}ᶜ P') (k : Zeros.Within {1}ᶜ C) (fin : R.curve.square.Fin C)
    (l : Rules.Within P C) (l' : Rules.Within C P') : ∀ᶠ α in R.curve.square.thin, ∀ F : Rules.Factor R.curve.square, mass (α + C) < F.width →
      letI I := sheaf (R.curve.tr σ (F.K α)) ⊔ sheaf (R.curve.tr σ (F.K C))
      sheafCorank I < mass α / 2 / F.width ∧
        ∀ᵐ v, quantile I (mass α / 2 / F.width) v ∈ Set.Icc (Z.exp σ * integral (R.curve.κ v) (P ·)) (Z.exp σ * integral (R.curve.κ v) (P' ·)) := by
  have ez := Z.exp_pos σ
  obtain ⟨A, a, pos, h⟩ := exists_squeeze R.curve σ (U := .univ) (C := Z.shift σ C) ⟨(l'.shift σ).2, (l'.shift σ).1.3, (l'.shift σ).1.1, Set.subset_univ _⟩
    (w.smul ez.le) (w'.smul ez.le) (fun y m => mul_lt_mul_of_pos_left ((l.3 y (tsupport_smul_subset_right (fun _ => Z.exp σ) P m)).trans_eq
      (congrArg C (central y).mul_inv_cancel.symm)) ez)
    fun y m => mul_lt_mul_of_pos_left (((l'.shift σ).3 y m).trans_eq (congrArg P' (central y).inv_left.eq.symm)) ez
  filter_upwards [thin_le (c := R.curve) (B := fun y => A (y * σ)) (a.2.comp (by fun_prop)) (fun y => a.nonneg (y * σ)) (by simpa),
    thin_within ((isClosed_tsupport C).compl_mem_nhds (k.4 · rfl))] with α le ⟨s, f, m⟩ F wide
  have z := inf_eq_zero s.3 k.3 (Set.disjoint_left.2 s.4)
  have cr : Crossing R.curve.square 0 (Z.shift σ α) (Z.shift σ C) := ⟨.zero, (f.shift σ).1, (fin.shift σ).1, funext fun _ => congrFun z _⟩
  have p := (f.shift σ).1.profile; have q := (fin.shift σ).1.profile
  replace wide : mass (Z.shift σ α + Z.shift σ C) < F.width := (mass_shift (φ := α + C) σ).trans_lt wide
  have tl := width_mul_tail_sub_cork_eq_crossTail F cr (by rwa [zero_add])
  rw [show R.curve.tr σ (F.K α) = _ from F.tr_K f.profile σ, show R.curve.tr σ (F.K C) = _ from F.tr_K fin.profile σ]
  have zero : sheafCorank (sheaf (F.K (Z.shift σ α)) ⊔ sheaf (F.K (Z.shift σ C))) = 0 := by
    rw [sheafCorank_unit, Hom.map_sup, sat_sheaf (F.bundle_kernel_of_finite cr.2), sat_sheaf (F.bundle_kernel_of_finite cr.3), ← F.K_inf p q
      ((mass_mono (p.sup q) (p.add q) (sup_le (le_add_of_nonneg_right q.1) (le_add_of_nonneg_left p.1))).trans wide.le), cr.4]; simp
  have lt := zero.trans_lt (div_pos (half_pos m) F.width_pos)
  simp only [zero_add, zero, sub_zero] at tl
  refine ⟨lt, ?_⟩
  filter_upwards [R.curve.isLocal, ae_lt_quantile_iff (sheaf (F.K (Z.shift σ α)) ⊔ sheaf (F.K (Z.shift σ C)))] with v loc iff
  replace iff := iff _ lt
  simp only [div_lt_iff₀' F.width_pos, tl] at iff
  obtain ⟨h₁, h₂⟩ := h _ p (fun y => (le (y * σ⁻¹)).trans_eq (by simp)) v _ loc.1
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul] at h₁ h₂
  exact ⟨le_of_not_gt fun l => lt_irrefl _ ((iff _ (quantile_nonneg ..)).2 ((half_lt_self m).trans_eq ((h₁ _ ⟨quantile_nonneg .., l⟩).trans (mass_shift σ)).symm)),
    not_lt.1 (mt (iff _ (mul_nonneg ez.le (integral_nonneg w'.3))).1 (h₂ ▸ (half_pos m).not_gt))⟩

theorem carries_within (w : Zeros.Within {1}ᶜ P) (t) :
    Carries R.curve (flowAt N t) ((1 : ℝ) • fun v => integral (R.curve.κ v) (P ·)) (Real.exp t • fun v => integral (R.curve.κ v) (P ·)) := by
  have i {P} (w : Zeros.Within {1}ᶜ P) := (integral_total ((crosses_total R.curve).radon.integrable w)).2.1
  obtain ⟨Q, q, one⟩ := exists_larger w
  refine Moves.closed (i w) (.of_forall fun _ => integral_nonneg w.3) zero_le_one (Real.exp_nonneg t) (∫ v, integral (R.curve.κ v) (Q ·))
    (eventually_mem_nhdsWithin.mono fun η (p : 0 < η) => ?_)
  have w' := w.add (q.smul p.le)
  obtain ⟨C, e, l, l'⟩ := R.curve.square.exists_elementary ⟨w.profile, w.1, fun z m => by simp [one z m, p]⟩ w'.isOpen
  have k : Zeros.Within {1}ᶜ C := ⟨l'.2, l'.1.3, l'.1.1, (Zeros.tsupport_subset_of_le l'.1.1 (l'.le w'.isOpen)).trans w'.4⟩
  obtain ⟨α, d, a, b⟩ := ((R.curve.square.eventually_diagonal one_pos).and ((quantile_cross Commute.one_left w w' k e.fin l l').and
    (quantile_cross (commute_flowAt (N := N) t) w w' k e.fin l l'))).exists
  obtain ⟨F, wide⟩ := (wide_gt (C := R.curve.square) (mass (α + C))).exists
  have near {s} {f : L'.Place → ℝ} (h : ∀ᵐ v, f v ∈ Set.Icc (s * integral (R.curve.κ v) (P ·)) (s * integral (R.curve.κ v) ((P + η • Q) ·))) :
      ∫ v, |s * integral (R.curve.κ v) (P ·) - f v| ≤ s * ((∫ v, integral (R.curve.κ v) (Q ·)) * η) := by
    rw [← integral_mul_const, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (((i q).mul_const η).const_mul s) (h.mono fun v h => ?_)
    rw [integral_add' ((R.curve.radon_κ v).integrable w) ((R.curve.radon_κ v).integrable (q.smul p.le))] at h
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul] at h
    exact (abs_of_nonpos (sub_nonpos.2 h.1)).trans_le (by dsimp only; linarith [h.2])
  specialize a F wide; specialize b F wide
  simp only [R.curve.tr_one, exp_flowAt, Flow.exp_one] at a b
  exact ⟨_, _, (stretches R _).quantile (Twin.sup (stretches R _).1 (twin_sheaf ⟨F.alg_K α, F.bundle_kernel_of_finite d.fin⟩) (twin_sheaf ⟨F.alg_K C, F.bundle_kernel_of_finite e.fin⟩)) a.1 b.1,
    near a.2, near b.2⟩

theorem stable_integral (n : 0 ≤ P) (i : Integrable P R.curve.κTotal) : Stable R fun v => integral (R.curve.κ v) (P ·) := fun t s s0 => by
  refine Moves.closed (integral_total i).2.1 (.of_forall fun _ => integral_nonneg n) s0 (by positivity) 1 (eventually_mem_nhdsWithin.mono fun ε p => ?_)
  obtain ⟨Q, q, l⟩ := exists_within_near (crosses_total R.curve).radon n i p
  obtain ⟨-, j, e⟩ := integral_total (i.sub ((crosses_total R.curve).radon.integrable q)).abs
  have near {s} (s0 : 0 ≤ s) : ∫ v, |s * integral (R.curve.κ v) (P ·) - s * integral (R.curve.κ v) (Q ·)| ≤ s * (1 * ε) := by
    simp only [← mul_sub, abs_mul, abs_of_nonneg s0, integral_const_mul, one_mul]
    refine mul_le_mul_of_nonneg_left ((integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) j ?_).trans (e.symm.trans_lt l).le) s0
    filter_upwards [(integral_total i).1] with v i
    rw [← integral_sub i ((R.curve.radon_κ v).integrable q)]; exact abs_integral_le_integral_abs
  exact ⟨_, _, Moves.congr (carries_within (R := R) (q.smul s0) t) (.of_forall fun _ => by simp [integral_const_mul])
    (.of_forall fun _ => by simp [integral_const_mul, mul_assoc]), near s0, near (by positivity)⟩

variable (R) in
theorem exists_crossings : ∃ B, IsCrossings R B := by
  obtain ⟨S, -, k, all⟩ := exists_rings Z
  obtain ⟨δ, pos, sum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable one_ne_zero (fun n => R.curve.κTotal (S n) + 1) fun n =>
    by simpa using ((crosses_total R.curve).radon.finite (k n).1 (k n).2).ne
  let g (z : Z) : ENNReal := ∑' n, (S n).indicator (fun _ => δ n) z
  have m (n) : Measurable ((S n).indicator fun _ => (δ n : ENNReal)) := measurable_const.indicator (k n).1.measurableSet
  have i : Integrable (fun z => (g z).toReal) R.curve.κTotal := by
    refine integrable_toReal_of_lintegral_ne_top (Measurable.tsum m).aemeasurable (ne_top_of_le_ne_top sum.ne_top ?_)
    rw [lintegral_tsum fun n => (m n).aemeasurable]
    exact ENNReal.tsum_le_tsum fun n => by rw [lintegral_indicator_const (k n).1.measurableSet, mul_comm]; gcongr; simp
  refine ⟨_, stable_integral (fun _ => ENNReal.toReal_nonneg) i, fun {ψ} w => ?_⟩
  obtain ⟨⟨n, sub⟩, C, le⟩ := And.intro (all _ w.2 w.4) (w.1.bounded_above_of_compact_support w.2)
  have C0 := (norm_nonneg _).trans (le 1)
  refine ⟨C / δ n, by positivity, (integral_total i).1.mono fun v i => ?_⟩
  rw [← integral_const_mul]
  refine integral_mono ((R.curve.radon_κ v).integrable w) (i.const_mul _) fun z => ?_
  by_cases h : ψ z = 0
  · rw [h]; positivity
  have : δ n ≤ (g z).toReal := ENNReal.toReal_mono (a := δ n) (ne_top_of_le_ne_top sum.ne_top (ENNReal.tsum_le_tsum fun n =>
    (Set.indicator_le_self _ _ z).trans (le_mul_of_one_le_left' le_add_self))) (le_trans (by simp [sub (subset_closure h)]) (ENNReal.le_tsum n))
  dsimp only
  grw [← this, div_mul_cancel₀ _ (mod_cast (pos n).ne')]; exact le_of_abs_le (le z)

end FormsAsCovers.Cover
