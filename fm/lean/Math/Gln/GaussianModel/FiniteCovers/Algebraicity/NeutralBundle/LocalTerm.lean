import Gln.GaussianModel.FiniteCovers.Algebraicity.NeutralBundle.EmbeddingsHeights
import Gln.GaussianModel.FiniteCovers.Algebraicity.NeutralBundle.LocalResponse
import Gln.GaussianModel.RankTwo.TameSystems.GaussianFlags.SemistableChains
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av.Build
open GaussianFoundations GaussianFoundations.Motives Host NeutralBundleDegrees FiniteCoverTheory.Flags MeasureTheory ProbabilityTheory
open GaussianFoundations.Integers (placesOver)
variable {W : Lin} [World W] {φ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)}

def both (y z : GaussianFoundations.Flag (W.Sub Unit)) : GaussianFoundations.Flag (W.Sub Unit) := (GaussianFoundations.Flag.map y left + GaussianFoundations.Flag.map z right)

structure IsTerm (j : GaussianFoundations.Flag (W.Sub Unit) → GaussianFoundations.Flag (W.Sub Unit) → ℝ) : Prop where
  map_dil {t : ℝ} (y m) : 0 ≤ t → j ((t : ℝ) • y : GaussianFoundations.Flag _) m = t * j y m
  zero (y) : j y 0 = 0
  map_shift (y m) (a b : ℝ) : j (GaussianFoundations.Flag.shift y a) (GaussianFoundations.Flag.shift m b) = j y m + a * GaussianFoundations.Flag.mean m + b * GaussianFoundations.Flag.mean y + a * b
  pair_le (y m) : GaussianFoundations.Flag.pair y m ≤ j y m
  neutral {y m : GaussianFoundations.Flag (W.Sub Unit)} : y.In (GaussianFoundations.Neutral ·) → m.In (GaussianFoundations.Neutral ·) → j y m = GaussianFoundations.Flag.pair y m
  quad (y y' m m') : j y m - j y m' - j y' m + j y' m' ≤ dist y y' * dist m m'
  add_pair_le_term (y) {m m' : GaussianFoundations.Flag (W.Sub Unit)} : m.In (GaussianFoundations.Neutral ·) → m'.In (GaussianFoundations.Neutral ·) → j y m + GaussianFoundations.Flag.pair y m' ≤ j y (m + m' : GaussianFoundations.Flag _)
  anti (y m) {s t : ℝ} : 0 < s → s ≤ t → j y ((t : ℝ) • m : GaussianFoundations.Flag _) / t ≤ j y ((s : ℝ) • m : GaussianFoundations.Flag _) / s
  mono {X Y : W.Sub Unit} {m m'} : X ≤ Y → m ≤ m' → j (GaussianFoundations.Flag.ind X) m' - j (GaussianFoundations.Flag.ind X) m ≤ j (GaussianFoundations.Flag.ind Y) m' - j (GaussianFoundations.Flag.ind Y) m
  emb {φ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} (y m) : IsEmb φ → j (GaussianFoundations.Flag.map y φ) (GaussianFoundations.Flag.map m φ) = j y m
  cyl {lo hi : W.Sub Unit} (Z m m') : lo ≤ hi → j (GaussianFoundations.Flag.ind (left lo ⊔ left hi ⊓ right Z)) (both m m') =
    (1 - GaussianFoundations.rk Z) * j (GaussianFoundations.Flag.ind lo) m + GaussianFoundations.rk Z * j (GaussianFoundations.Flag.ind hi) m + GaussianFoundations.rk lo * GaussianFoundations.Flag.mean m' + (GaussianFoundations.rk hi - GaussianFoundations.rk lo) * j (GaussianFoundations.Flag.ind Z) m'
  prod (y m y' m') : j (both y y') (both m m') = j y m + j y' m' + GaussianFoundations.Flag.mean y * GaussianFoundations.Flag.mean m' + GaussianFoundations.Flag.mean y' * GaussianFoundations.Flag.mean m

theorem in_left (y : GaussianFoundations.Flag (W.Sub Unit)) : (GaussianFoundations.Flag.map y left).In (On (.range TestsBoundedBy.even) ·) := fun t =>
  (congrArg _ (map_apply_of_isSpec left_embed.toIsSpec y t)).mpr (on_left _)

theorem in_right (y : GaussianFoundations.Flag (W.Sub Unit)) : (GaussianFoundations.Flag.map y right).In (On (.range TestsBoundedBy.even)ᶜ ·) := fun t =>
  (congrArg _ (map_apply_of_isSpec embed_right.toIsSpec y t)).mpr (on_right _)

variable (W) in
theorem dense_simple : Dense {y : GaussianFoundations.Flag (W.Sub Unit) | y.Simple} := Metric.dense_iff.2 fun y _ p =>
  let ⟨z, s, d, _⟩ := Flag.exists_simple y (half_pos p)
  ⟨(z), d.trans_lt (half_lt_self p), s⟩

variable [Sheaves W] [Places W]

theorem pair_indic_val (X : W.Sub Unit) (m) : GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind X) m = m.meanOn X := by rw [GaussianFoundations.Flag.pair_comm]; simp

theorem isTerm_pair : IsTerm (W := W) GaussianFoundations.Flag.pair where
  map_dil _ _ p := GaussianFoundations.Flag.pair_smul_left _ _ p ..
  zero := by simp
  map_shift y m a b := by simp -failIfUnchanged only [GaussianFoundations.Flag.pair_shift_left, GaussianFoundations.Flag.pair_shift_right, GaussianFoundations.Flag.mean_shift, total_eq]; ring
  pair_le _ _ := le_rfl
  neutral _ _ := rfl
  quad y y' m m' := by linarith [quadrilateral y y' m m']
  add_pair_le_term y m m' _ _ := by simpa only [GaussianFoundations.Flag.pair_comm y] using GaussianFoundations.Flag.le_pair_add_left m m' y
  anti y m s t p l := by simp [GaussianFoundations.Flag.pair_smul_right _ _ p.le, GaussianFoundations.Flag.pair_smul_right _ _ (p.le.trans l), p.ne', (p.trans_le l).ne']
  mono {X Y m m'} l k := by simp only [pair_indic_val]; linarith [RampLaws.meanOn_sub_mono (Iff.rfl.1 k) l]
  emb _ _ h := h.embed.pair ..
  cyl {lo hi} Z m m' l := by
    have := Maass.Gauss.meanOn_layer (in_left m) (in_right m') (on_left lo) (on_left hi) (on_right Z) (GaussianFoundations.Flag.Map.mono left l)
    rw [pair_indic_val, both, this]
    simp -failIfUnchanged only [← pair_indic_val, ← map_ind_of_isSpec (left_embed (V := W)).toIsSpec, ← map_ind_of_isSpec (embed_right (V := W)).toIsSpec,
      left_embed.pair, embed_right.pair, left_embed.rk_eq, embed_right.rk_eq, embed_right.mean]
    ring
  prod _ _ _ _ := (NeutralBundleDegrees.indep isProd).pair_sum ..

theorem response_map_embedding (h : IsEmb φ) (v a) (y m : GaussianFoundations.Flag (W.Sub Unit)) : response v a (GaussianFoundations.Flag.map m φ) (GaussianFoundations.Flag.map y φ) = response v a m y := by
  obtain ⟨S, c, o⟩ := Flag.exists_sites y
  obtain ⟨T, d, i⟩ := Flag.exists_sites m
  obtain ⟨τ, g, e⟩ := h.exists_perm (c.union d)
  rw [← rampPairing_perm v a g m, ← rampPairing_aut v a τ (m.map (.ofEmb _))]
  congr 1 <;> refine GaussianFoundations.Flag.ext fun t => (map_apply_of_isSpec h.embed.toIsSpec _ t).trans (e _ ?_)
  exacts [On.inr (i t), On.inl (o t)]

@[fun_prop] theorem continuous_response_comp {T : Type*} [TopologicalSpace T] (v a) {m y : T → GaussianFoundations.Flag (W.Sub Unit)} (h : Continuous m) (k : Continuous y) :
    Continuous fun t => response v a (m t) (y t) := continuous_iff_continuousAt.2 fun s => tendsto_iff_dist_tendsto_zero.2 <|
  squeeze_zero (g := fun t => dist (m t) (m s) * ‖y t‖ + ‖m s‖ * dist (y t) (y s)) (fun _ => dist_nonneg) (fun t => by
    simp -failIfUnchanged only [FiniteCoverTheory.Flags.dist_eq_d2]
    grw [Real.dist_eq, abs_sub_le _ (response v a (m s) (y t)), abs_rampPairing_sub_left, abs_rampPairing_sub_right, rampDist_le_l2Dist]
    simp) (Continuous.tendsto' (by fun_prop) _ _ (by simp))

theorem isTerm_response_of_regularPlace {v : W.Place} {a : ℝ} (r : RegularPlace v) (q : 0 < a) : IsTerm fun y m => response v a m y where
  map_dil _ _ := rampPairing_smul_right _ _ _ _
  zero := by simp
  map_shift y m s t := by simp -failIfUnchanged [rampPairing_shift_left, rampPairing_shift_right]; ring
  pair_le y m := by rw [GaussianFoundations.Flag.pair_comm]; exact pair_le_rampPairing ..
  neutral h k := by rw [GaussianFoundations.Flag.pair_comm]; exact rampPairing_neutral _ _ k h
  quad y y' m m' := by
    have := le_of_abs_le (response_four_point v a m m' y y')
    exact this.trans ((mul_le_mul_of_nonneg_right (rampDist_le_l2Dist ..) (by simp)).trans_eq (mul_comm ..))
  add_pair_le_term y m m' h k := by rw [GaussianFoundations.Flag.pair_comm]; exact SlidingFunctions.le_rampPairing_add_left v a _ h k
  anti y m s t p l := by
    simpa [rampPairing_smul_left v _ _ q p.le, rampPairing_smul_left v _ _ q (p.le.trans l), p.ne', (p.trans_le l).ne'] using
      rampPairing_anti v m y (mul_pos p q) (mul_le_mul_of_nonneg_right l q.le)
  mono {X Y m m'} l k := by simp -failIfUnchanged only []; linarith [response_sub_mono₂ v a l (Iff.rfl.1 k)]
  emb _ _ h := response_map_embedding h ..
  cyl {lo hi} Z m m' l := by
    have b := Degrees.dense (L := W) (ι := Unit)
    have c := GaussianFoundations.Flag.Map.continuous (left : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit))
    have d := GaussianFoundations.Flag.Map.continuous (right : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit))
    have c' := (left_embed (V := W)).continuous_map
    have d' := (embed_right (V := W)).continuous_map
    rw [← sup_eq_right.2 l]
    refine (b.prod (b.prod (b.prod ((dense_simple W).prod (dense_simple W))))).induction (P := fun (lo, hi, Z, m, m') =>
      response v a (both m m') (GaussianFoundations.Flag.ind (left lo ⊔ left (lo ⊔ hi) ⊓ right Z)) = (1 - GaussianFoundations.rk Z) * response v a m (GaussianFoundations.Flag.ind lo) +
        GaussianFoundations.rk Z * response v a m (GaussianFoundations.Flag.ind (lo ⊔ hi)) + GaussianFoundations.rk lo * GaussianFoundations.Flag.mean m' + (GaussianFoundations.rk (lo ⊔ hi) - GaussianFoundations.rk lo) * response v a m' (GaussianFoundations.Flag.ind Z))
      (fun ⟨lo, hi, Z, m, m'⟩ ⟨x, y, z, s, t⟩ => ?_) (isClosed_eq (by unfold both; fun_prop) (by fun_prop)) (lo, hi, Z, m, m')
    have B {φ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} (e : IsEmb φ) {X : W.Sub Unit} (x : Bdl X) : Bdl (φ X) := by
      rwa [← Flag.eheight_ne_top, ht_emb e, Flag.eheight_ne_top]
    have S {φ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} (e : IsEmb φ) {m : GaussianFoundations.Flag (W.Sub Unit)} (x : m.Simple) : (GaussianFoundations.Flag.map m φ).Simple :=
      ⟨by simpa only [Flag.LawSupportedIn, e.embed.toIsSpec.law] using x.scores, fun t => B e (x.bdl t)⟩
    refine (response_cylinder_eq r q (S isEmb_left s) (S isEmb_right t) (in_left m) (in_right m') (B isEmb_left x) (B isEmb_left (Bdl.sup x y))
      (B isEmb_right z) (on_left _) (on_left _) (on_right _) (GaussianFoundations.Flag.Map.mono left le_sup_left)).trans ?_
    simp -failIfUnchanged only [← map_ind_of_isSpec (left_embed (V := W)).toIsSpec, ← map_ind_of_isSpec (embed_right (V := W)).toIsSpec,
      response_map_embedding isEmb_left, response_map_embedding isEmb_right, left_embed.rk_eq, embed_right.rk_eq, embed_right.mean]
  prod y m y' m' := by
    refine (response_add_add_bound r a (in_left m) (in_left y) (in_right m') (in_right y')).trans ?_
    simp -failIfUnchanged only [left_embed.mean, embed_right.mean, response_map_embedding isEmb_left, response_map_embedding isEmb_right]; ring

theorem IsTerm.integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {j : GaussianFoundations.Flag (W.Sub Unit) → GaussianFoundations.Flag (W.Sub Unit) → Ω → ℝ}
    (i : ∀ y m, Integrable (j y m) μ) (h : ∀ᵐ ω ∂μ, IsTerm (j · · ω)) : IsTerm fun y m => ∫ ω, j y m ω ∂μ := by
  have le {f g : Ω → ℝ} (l : ∀ ω, IsTerm (j · · ω) → f ω ≤ g ω) (a : Integrable f μ) (b : Integrable g μ) := integral_mono_ae a b (h.mono l)
  have eq {f g : Ω → ℝ} (l : ∀ ω, IsTerm (j · · ω) → f ω = g ω) := integral_congr_ae (h.mono l)
  refine ⟨fun y m p => ?_, fun y => ?_, fun y m a b => ?_, fun y m => ?_, fun a b => ?_, fun y y' m m' => ?_, fun y _ _ a b => ?_,
    fun y m _ _ a b => ?_, fun a b => ?_, fun y m e => ?_, fun Z m m' l => ?_, fun y m y' m' => ?_⟩ <;>
    [have := eq fun _ k => k.map_dil y m p; have := eq fun _ k => k.zero y; have := eq fun _ k => k.map_shift y m a b;
      have := le (fun _ k => k.pair_le y m) (by fun_prop) (by fun_prop); have := eq fun _ k => k.neutral a b;
      have := le (fun _ k => k.quad y y' m m') (by fun_prop) (by fun_prop); have := le (fun _ k => k.add_pair_le_term y a b) (by fun_prop) (by fun_prop);
      have := le (fun _ k => k.anti y m a b) (by fun_prop) (by fun_prop); have := le (fun _ k => k.mono a b) (by fun_prop) (by fun_prop);
      have := eq fun _ k => k.emb y m e; have := eq fun _ k => k.cyl Z m m' l; have := eq fun _ k => k.prod y m y' m'] <;>
    simpa (disch := fun_prop) only [integral_add, integral_sub, integral_const_mul, integral_div, integral_const, probReal_univ, one_smul] using this

variable {D : PrimeDivisors W Nat.Primes} {G : Type} [Finite G] (K : Cells D G) (p : Nat.Primes) (γ : G) (y m : GaussianFoundations.Flag (W.Sub Unit))

def places : Set W.Place := {ω | K.Split p → K.cell p ω = γ}

def chance : Measure W.Place := (placesOver D p)[|places K p γ]

theorem isPart_places : IsPart D p (places K p γ) := by by_cases s : K.Split p <;> simp [places, s, K.isPart, IsPart.univ]

instance : IsProbabilityMeasure (chance K p γ) := cond_isProbabilityMeasure fun z => by
  have : Nonempty G := ⟨γ⟩
  by_cases s : K.Split p <;> simp [places, s] at z
  simpa [measureReal_def, z, Nat.card_pos.ne'] using (K.law γ s).symm

variable {K p γ} in
theorem ae_chance {P : W.Place → Prop} (h : ∀ᵐ ω ∂placesOver D p, ω ∈ places K p γ → P ω) : ∀ᵐ ω ∂chance K p γ, P ω :=
  (ae_cond_mem (isPart_places K p γ).measurableSet).mp (cond_absolutelyContinuous.ae_le h)

theorem chance_liesOver : ∀ᵐ ω ∂chance K p γ, LiesOver D p ω := cond_absolutelyContinuous.ae_le (ae_liesOver D p)

variable (D) in
theorem integrable_rampPairing (μ : Measure W.Place) [IsFiniteMeasure μ] : Integrable (fun ω => response ω (D.ord p ω) m y) μ :=
  .of_bound (measurable_id.response (Places.measurable_order _)).aestronglyMeasurable _ (.of_forall fun _ => abs_rampPairing_le ..)

def term (v : ℕ × G) (y m : GaussianFoundations.Flag (W.Sub Unit)) : ℝ :=
  if h : v.1.Prime then ∫ ω, response ω (D.ord ⟨v.1, h⟩ ω) m y ∂chance K ⟨v.1, h⟩ v.2 else GaussianFoundations.Flag.pair y m

theorem term_prime : term K (p.val, γ) y m = ∫ ω, response ω (D.ord p ω) m y ∂chance K p γ := dite_eq_left p.2

theorem term_generic {v : ℕ × G} (y m) (h : ¬v.1.Prime) : term K v y m = GaussianFoundations.Flag.pair y m := dite_eq_right h

theorem term_unsplit {p : ℕ} (γ γ' : G) (y m) (h : ¬K.Split p) : term K (p, γ) y m = term K (p, γ') y m := by simp [term, chance, places, h]

theorem isTerm (v : ℕ × G) : IsTerm (term K v) := by
  have k (p) := IsTerm.integral (fun y m => integrable_rampPairing D p y m (chance K p v.2))
    ((chance_liesOver K p v.2).mono fun _ o => isTerm_response_of_regularPlace o.regular o.pos)
  unfold term
  split_ifs
  exacts [k _, isTerm_pair]

@[simp] theorem term_zero (v) : term K v y 0 = 0 := (isTerm K v).zero y

variable {p γ m} in
theorem term_full {X : W.Sub Unit} (c : Capped m)
    (h : ∀ Δ > 0, ∀ᵐ ω ∂placesOver D p, ω ∈ places K p γ → ReductionLE ω (Δ * D.ord p ω) (DFunLike.coe (F := GaussianFoundations.Flag _) m Δ) X) : GaussianFoundations.Flag.mean m ≤ term K (p.val, γ) (GaussianFoundations.Flag.ind X) m := by
  obtain ⟨b, s, q⟩ := (c.eventually.and (Filter.eventually_gt_atTop 0)).exists
  rw [term_prime]
  refine le_trans (by simp) (integral_mono_ae (integrable_const (GaussianFoundations.Flag.mean m)) (integrable_rampPairing ..) ?_)
  filter_upwards [chance_liesOver K p γ, ae_all_iff.2 fun Δ : ℚ => Filter.eventually_imp_distrib_left.2 fun d => ae_chance (h Δ d)] with ω o k
  exact localResponse_full o.regular o.pos q (inCap_iff_val.1 s) k

theorem pair_hat_le {v : W.Place} {b : ℝ} (r : RegularPlace v) (q : 0 < b) :
    Flag.pair (RampLaws.hat v b m) (RampLaws.hat v b y) ≤ GaussianFoundations.Flag.pair (GaussianFoundations.Flag.map y (fibreAt v).red) (GaussianFoundations.Flag.map m (fibreAt v).red) := by
  have g := (fibreAt v).grade_red
  rw [GaussianFoundations.Flag.pair_comm (GaussianFoundations.Flag.map y _)]
  refine (Flag.integrates_pair ..).le (Flag.integrates_pair ..) fun t => sub_le_sub ((Flag.integrates_meanOn ..).le
    (Flag.integrates_meanOn ..) fun s => ?_) (by simp [g.mean])
  have a := rk_sup_add_inf (Places.val v (m s)) (Places.val v (y t))
  have c := rk_sup_add_inf (redAt v b (m s)) (redAt v b (y t))
  change rk (redAt v b (m s) ⊓ redAt v b (y t)) - (if _ then rk (redAt v b (y t)) else _) ≤
    rk (toFull v (Places.val v (m s)) ⊓ toFull v (Places.val v (y t))) - if _ then rk (toFull v (Places.val v (y t))) else _
  simp only [← Hom.map_inf, Emb.rk_eq, Spec.rk_eq] at a c ⊢
  linarith [r.rk_val_sup_le q (m s) (y t)]

theorem term_le {ε : ℝ} (e : 0 < ε) : ∃ ω : W.Place, term K (p.val, γ) y m ≤ GaussianFoundations.Flag.pair (GaussianFoundations.Flag.map y (fibreAt ω).red) (GaussianFoundations.Flag.map m (fibreAt ω).red) + ε := by
  obtain ⟨ω, l, o⟩ := ((frequently_ae_iff.2 (measure_integral_le_pos (integrable_rampPairing D p y m (chance K p γ))).ne').and_eventually
    (chance_liesOver K p γ)).exists
  obtain ⟨δ, d, k⟩ := exists_pos_mul_lt e ‖y‖
  have a := mul_pos two_pos o.pos
  have := SlidingFunctions.Averages.response_le_pair_hat_add ω o.pos (mul_pos d a) m y
  rw [mul_div_cancel_right₀ _ a.ne'] at this
  exact ⟨ω, by rw [term_prime]; linarith [pair_hat_le y m o.regular (mul_pos d a)]⟩

end FiniteCoverTheory.DivisibilityMarkings.Av.Build
