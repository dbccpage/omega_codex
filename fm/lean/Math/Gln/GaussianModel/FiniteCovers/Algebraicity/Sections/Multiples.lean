import Gln.GaussianModel.FiniteCovers.Algebraicity.Sections.SectionCount
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av.Surface
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open Host FiniteCoverTheory.Flags Real NeutralBundleDegrees Filter Topology MeasureTheory Sec
open scoped ENNReal
variable {W : Lin} [World W] [Sheaves W] [Places W] {𝒟 : PrimeDivisors W Nat.Primes} {G : Type} [Group G] [Fintype G] {K : Cells 𝒟 G} [inst : Terms W K] {Q : Surface K}
  {S : Finset ℕ} {p p' : ℕ} {c s t a a' b : ℝ} {B : Strip G} {C C' : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {X Y : W.Sub Unit}
  {m r : ℝ} {Z : W.Sub Unit} {U U' : GaussianFoundations.Flag (W.Sub Unit)}

theorem exc_inf_horizontalVanishing (Y : W.Sub Unit) (h : a ≤ b) :
    GaussianFoundations.exc (Y ⊓ Q.horizontalVanishing p a) (Q.horizontalVanishing p b) = GaussianFoundations.rk (Y ⊓ Q.horizontalVanishing p a) - GaussianFoundations.rk (Y ⊓ Q.horizontalVanishing p b) := by
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (antitone_horizontalVanishing h)]

theorem len_sub_mono (le : X ≤ Y) (h : a ≤ b) :
    GaussianFoundations.rk (X ⊓ Q.horizontalVanishing p a) - GaussianFoundations.rk (X ⊓ Q.horizontalVanishing p b) ≤ GaussianFoundations.rk (Y ⊓ Q.horizontalVanishing p a) - GaussianFoundations.rk (Y ⊓ Q.horizontalVanishing p b) := by
  simpa only [exc_inf_horizontalVanishing _ h] using FiniteCoverTheory.Flags.excess_mono_left (inf_le_inf_right (Q.horizontalVanishing p a) le) (Q.horizontalVanishing p b)

theorem zeros_top (a a' : ℝ) (Y : W.Sub Unit) : Y ⊓ Q.zeros p p' ⊤ a a' = Y ⊓ Q.horizontalVanishing p' a' ⊓ Q.horizontalVanishing p a := by
  rw [zeros, GaussianFoundations.Flag.Map.top, top_inf_eq, inf_assoc]

namespace Frame
variable (f : Q.Frame S p p' c) (k : Q.Small S C)
include f k

private theorem len_le_of_sparse (z : Q.IsCurve Z m) (h : Q.Sparse p r Y) (le : Y ≤ Q.sections S C) (a0 : 0 ≤ a) (a0' : 0 ≤ a')
    (lt : a + a' + m ≤ t) : GaussianFoundations.rk (Y ⊓ Q.zeros p p' Z a a') ≤ rank C t + (t - (a + a' + m)) * r := by
  have ab : a ≤ t - a' - m := by linarith
  have x := (len_sub_mono (inf_le_left (b := Q.zeros p p' Z a a')) ab).trans (h _ _ a0 ab)
  have y := (len_le_len (inf_le_inf_right _ le)).trans_eq (f.len_sections k z (a0.trans ab) a0')
  rw [inf_assoc, inf_assoc, zeros_inf le_rfl, zeros_inf ab] at x
  rw [show t - a' - m + a' + m = t by ring] at y
  linarith

private theorem le_len_of (z : Q.IsCurve Z m)
    (h : ∀ a a', 0 ≤ a → 0 ≤ a' → Q.sections S C ⊓ Q.zeros p p' Z a a' ≤ U (a + a' + m)) (a0 : 0 ≤ a) (a0' : 0 ≤ a')
    (le : a + a' + m ≤ t) : rank C t + (t - (a + a' + m)) * rho C t ≤ GaussianFoundations.rk (U t ⊓ Q.zeros p p' Z a a') := by
  have base {a} (a0 : 0 ≤ a) := (f.len_sections k z a0 a0').ge.trans (len_le_len (le_inf (h a a' a0 a0') inf_le_right))
  obtain rfl | lt := le.eq_or_lt
  · simpa using base a0
  refine le_of_tendsto_of_tendsto (((tendsto_id.sub_const _).mul_const _).const_add _ |>.mono_left nhdsWithin_le_nhds)
    ((tendsto_step U t).inf_nhds tendsto_const_nhds).toLen (mem_of_superset (Ioo_mem_nhdsLT lt) fun s ⟨x, y⟩ => ?_)
  have pos := sub_pos.2 y
  have := le_of_second_order (a := a) (b := s - a' - m) (g := fun b => -GaussianFoundations.rk (U s ⊓ Q.zeros p p' Z b a') - b * rho C t)
    (n := fun b => -(b / (t - s))) (by linarith) fun u v au uv vs => by
      have u0 := a0.trans au
      have w : a' ≤ s - u - m := by linarith
      have e : u + (s - u - m) + m = s := by ring
      have d := len_sub_mono (Q := Q) (p := p) (le_inf (h u _ u0 (a0'.trans w)) (inf_le_right.trans (zeros_anti le_rfl w))) uv
      simp only [inf_assoc, zeros_inf le_rfl, zeros_inf uv, f.len_sections k z u0 (a0'.trans w),
        f.len_sections k z (u0.trans uv) (a0'.trans w), e] at d
      have : rho C t - rho C (v + (s - u - m) + m) ≤ v / (t - s) - u / (t - s) := by
        rw [← sub_div]
        obtain l | l := le_total (v + (s - u - m) + m) t
        · exact (sub_nonpos.2 (len_le_len (GaussianFoundations.Flag.antitone _ (sub_le_sub_right l 1)))).trans (div_nonneg (sub_nonneg.2 uv) pos.le)
        · exact ((sub_le_self _ (GaussianFoundations.rk_nonneg _)).trans (len_le_one _)).trans ((one_le_div pos).2 (by linarith))
      linarith [(rank_sub C (s := s) (t := v + (s - u - m) + m) (by linarith)).1, mul_le_mul_of_nonneg_left this (sub_nonneg.2 uv)]
  have b := base (a := s - a' - m) (by linarith)
  rw [show s - a' - m + a' + m = s by ring] at b
  simp only [Set.mem_ofPred_eq, id]
  linarith [(rank_sub C y.le).1, mul_nonneg pos.le (show 0 ≤ rho C t from GaussianFoundations.rk_nonneg _)]

theorem exists_spans : ∃ U, Q.Spans S p p' c C U := by
  obtain ⟨U, cap, ge, least, made⟩ := exists_span (fun a a' => Q.sections S C ⊓ Q.zeros p p' ⊤ a a') fun a a' x y z =>
    GaussianFoundations.rk_eq_zero.1 ((f.len_sections k isCurve_top x y).trans (k.rank_eq_zero (by linarith)))
  have sub {t} (pos : 0 < t) : DFunLike.coe (F := GaussianFoundations.Flag _) U t ≤ Q.sections S C := least (half_pos pos) (half_lt_self pos) fun _ _ _ => inf_le_left
  have sparse {t Y} (pos : 0 < t) (h : Q.Bounded c C t Y) : Q.Sparse p (rho C t) (DFunLike.coe (F := GaussianFoundations.Flag _) U t ⊔ Y) := fun a b a0 ab => by
    have := (tendsto_step (GaussianFoundations.Flag.shift (av C) 1) t).toLen.const_mul (b - a)
    simp only [GaussianFoundations.Flag.shift_apply] at this
    refine ge_of_tendsto this (mem_of_superset (Ioo_mem_nhdsLT pos) fun s ⟨x, y⟩ => ?_)
    refine (len_sub_mono (Y := sSup {Y | Q.Bounded c C s Y}) (sup_le (least x y fun a a' le =>
      le_sSup ((f.bounded k isCurve_top a a').mono (by linarith))) (le_sSup (h.mono y.le))) ab).trans ?_
    exact sSup_mem_of_isClosed (D := {Y | Q.Bounded c C s Y})
      (E := {Y | GaussianFoundations.rk (Y ⊓ Q.horizontalVanishing p a) - GaussianFoundations.rk (Y ⊓ Q.horizontalVanishing p b) ≤ (b - a) * rho C s}) Bounded.bot (fun _ x _ y => Bounded.sup x y)
      (fun _ h => Bounded.sparse h f.fst k a b a0 ab)
      (isClosed_le ((continuous_id.inf continuous_const).len.sub (continuous_id.inf continuous_const).len) continuous_const)
  have top (Y : W.Sub Unit) : Y ⊓ Q.zeros p p' ⊤ 0 0 = Y := by
    rw [zeros_top, horizontalVanishing_of_nonpos f.fst le_rfl, horizontalVanishing_of_nonpos f.snd le_rfl, inf_top_eq, inf_top_eq]
  have max {t Y} (h : Q.Bounded c C t Y) (le : Y ≤ Q.sections S C) : Y ≤ DFunLike.coe (F := GaussianFoundations.Flag _) U t := by
    obtain neg | pos := le_or_gt t 0
    · exact le_top.trans (step_eq_top cap neg).ge
    have := (f.len_le_of_sparse k isCurve_top (sparse pos h) (sup_le (sub pos) le) le_rfl le_rfl (t := t) (by linarith)).trans
      (f.le_len_of k isCurve_top (U := U) (by simpa only [add_zero] using ge) le_rfl le_rfl (by linarith))
    rw [top, top] at this
    exact le_sup_right.trans (GaussianFoundations.eq_of_le_of_rk_le le_sup_left this).ge
  have count {Z m t a a'} (z : Q.IsCurve Z m) (pos : 0 < t) (a0 : 0 ≤ a) (a0' : 0 ≤ a') (le : a + a' + m ≤ t) :=
    (f.len_le_of_sparse k z (sup_bot_eq (DFunLike.coe (F := GaussianFoundations.Flag _) U t) ▸ sparse pos .bot) (sub pos) a0 a0' le).antisymm
      (f.le_len_of k z (fun a a' _ _ => max (f.bounded k z a a') inf_le_left) a0 a0' le)
  have low {X Y : W.Sub Unit} {m θ t : ℝ} (le : θ ≤ Max.max t (3 / 4)) (up : GaussianFoundations.exc X Y ≤ m)
      (h : ∀ t > 0, θ ≤ t → GaussianFoundations.exc (DFunLike.coe (F := GaussianFoundations.Flag _) U t ⊓ X) Y = m * rho C t) : GaussianFoundations.exc (DFunLike.coe (F := GaussianFoundations.Flag _) U t ⊓ X) Y = m * rho C t := by
    obtain l | l := le_total (3 / 4) t
    · exact h t (by linarith) (le.trans_eq (max_eq_left l))
    have := h (3 / 4) (by norm_num) (le.trans_eq (max_eq_right l))
    rw [k.rho_eq_one le_rfl, mul_one] at this
    rw [k.rho_eq_one l, mul_one]
    exact ((FiniteCoverTheory.Flags.excess_mono_left inf_le_right _).trans up).antisymm (this.ge.trans (FiniteCoverTheory.Flags.excess_mono_left (inf_le_inf_right _ (GaussianFoundations.Flag.antitone _ l)) _))
  have ker {t a' B} (th : Thin B) (a0 : 0 ≤ a') (le : a' + B.mass ≤ Max.max t (3 / 4)) :
      GaussianFoundations.exc (DFunLike.coe (F := GaussianFoundations.Flag _) U t ⊓ Q.horizontalVanishing p' a') (Q.stripVanishing B) = B.mass * rho C t := by
    refine low le ((gap_embed embL _ _).trans_le (th.gap_le _)) fun t pos le => ?_
    have x := count isCurve_top pos le_rfl a0 (by linarith [th.mass_pos])
    have y := count th.isCurve pos le_rfl a0 (by linarith)
    simp only [zeros, horizontalVanishing_of_nonpos f.fst le_rfl, GaussianFoundations.Flag.Map.top, inf_top_eq, top_inf_eq] at x y
    rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_comm _ (Q.stripVanishing B), x, y]; ring
  have mem (D : CompleteSublattice (W.Sub Unit)) (l : ∀ X, extendedHeight X = 0 → left X ∈ D)
      (r : ∀ v t, right ((C v) t) ∈ D) := made D fun a a' => Sec.inf_mem (sections_mem f.good l r) <| Sec.inf_mem
    (Sec.inf_mem (l _ ht_top) (l _ (neutral_iff.1 (Q.neutral_ord f.snd) _))) (l _ (neutral_iff.1 (Q.neutral_ord f.fst) _))
  refine ⟨U, cap, neutral_iff.2 fun t => mem_neutrals.1 (mem _ left_mem_neutrals k.mem_neutrals t), mem,
    fun v pos => (sub pos).trans (f.sections_le k v), fun {t} a a' pos => ?_, ker, fun {t a b a'} a0 ab a0' le => ?_, fun {B} th => ?_⟩
  · rw [← zeros_top]
    exact (inf_le_inf_right _ (sub pos)).trans (max ((f.bounded k isCurve_top a a').mono (by simp)) inf_le_left)
  · obtain b1 | b1 := le_or_gt b 1
    swap
    · have : 1 < t := by rcases le_max_iff.1 le with h | h <;> linarith
      rw [step_eq_bot cap this, k.rho_eq_zero this]; simp [FiniteCoverTheory.Flags.exc_eq_zero_of_le, gap_of_le]
    rw [inf_assoc]
    refine low le ((FiniteCoverTheory.Flags.excess_mono_left inf_le_right _).trans_eq ((gap_embed embL _ _).trans (gap_ord_ord f.fst a0 ab b1))) fun t pos le => ?_
    rw [← inf_assoc, exc_inf_horizontalVanishing _ ab, ← zeros_top, ← zeros_top, count isCurve_top pos a0 a0' (by linarith),
      count isCurve_top pos (a0.trans ab) a0' (by linarith)]
    ring
  · rw [d1_eq_two_mul fun t => ?_]
    · refine mul_le_mul_of_nonneg_left ((gap_add_source ..).trans ?_) zero_le_two
      rw [gap_of_le le_sup_left, zero_add]
      refine f.gap_le k th cap fun t pos => ge_of_tendsto (tendsto_step _ t) (mem_of_superset (Ioo_mem_nhdsLT pos) fun s m =>
        least m.1 m.2 fun a a' le => ?_)
      rw [zeros_top]
      exact (f.le_step_jets k (exp_pos _) _ a a').trans (GaussianFoundations.Flag.antitone _ le)
    simp only [GaussianFoundations.Flag.sup_apply, GaussianFoundations.Flag.ind_apply, GaussianFoundations.Flag.map_apply]
    split_ifs with x y
    · simp
    · have a := ker (t := t) th le_rfl (le_max_of_le_right (by linarith [th.mass_le_quarter]))
      have b := rk_sup_inf_of_isProd Host.isProd (le_top (a := Q.ker B)) ((lam C B) t)
      rw [horizontalVanishing_of_nonpos f.snd le_rfl, inf_top_eq, FiniteCoverTheory.Flags.excess_eq_rank_sup_sub, sup_comm, th.rk_stripVanishing] at a
      rw [GaussianFoundations.Flag.Map.top, top_inf_eq, k.len_step, th.len_ker, len_whole, total_eq] at b
      linarith
    · rw [step_eq_bot cap (not_le.1 y), step_eq_bot (k.inCap_lam B) (not_le.1 y), GaussianFoundations.Flag.Map.bot]

end Frame

theorem Fills.gap_le_of_agree {ι : Type} {I : Finset ι} {B : ι → Strip G} {v lo hi} (f : Q.Fills (fibreAt (Q.place v)) I B lo hi) {α ς η : ℝ}
    (sum : ∑ i ∈ I, (B i).mass = α) (all : GaussianFoundations.exc hi lo ≤ α) (n : extendedHeight lo = 0) (k : Q.Small S C) (k' : Q.Small S C')
    (nU : Neutral U) (nU' : Neutral U') (le : U ⊔ U' ≤ GaussianFoundations.Flag.ind (left hi))
    (near : ∀ i ∈ I, GaussianFoundations.Flag.excess U (GaussianFoundations.Flag.ind (Q.stripVanishing (B i)) ⊔ GaussianFoundations.Flag.map (lam C (B i)) right) 0 ≤ (B i).mass * ς)
    (near' : ∀ i ∈ I, GaussianFoundations.Flag.excess U' (GaussianFoundations.Flag.ind (Q.stripVanishing (B i)) ⊔ GaussianFoundations.Flag.map (lam C' (B i)) right) 0 ≤ (B i).mass * ς)
    (agree : ∀ i ∈ I, Q.Agree v C C' (B i).σ η) :
    GaussianFoundations.Flag.excess U (U' ⊔ GaussianFoundations.Flag.ind (left lo)) 0 ≤ α * (1 + GaussianFoundations.Flag.mean (av C') + η + 2 * ς) - GaussianFoundations.Flag.excess U' (GaussianFoundations.Flag.ind (left lo)) 0 := by
  have g := (fibreAt (Q.place v)).grade_red
  have := (f.gap_sup_le (sum ▸ all) n nU nU' le (fun i => lam C (B i)) fun i => lam C' (B i)).trans
    (Finset.sum_le_sum (g := fun i => (B i).mass * (1 + GaussianFoundations.Flag.mean (av C') + η + 2 * ς)) fun i m => by
      have d : GaussianFoundations.Flag.excess (GaussianFoundations.Flag.map (lam C (B i)) (fibreAt (Q.place v)).red) (GaussianFoundations.Flag.map (lam C' (B i)) (fibreAt (Q.place v)).red) 0 ≤ η := by
        simp only [lam, map_shift_of_isSpec g, gap_shift]
        exact (gap_le_dist (by simpa using g.rk_top) _ _).trans (agree i m _ (exp_pos _))
      rw [gap_eq_sup, mean_map_of_isSpec g, len_lam k'.isMarking] at d
      rw [gap_of_ge (le_sup_of_le_left (k.lam_nonneg _ _)), GaussianFoundations.Flag.mean_zero]
      linarith [near i m, near' i m, mul_le_mul_of_nonneg_left d (f.thin i m).mass_pos.le])
  rw [← Finset.sum_mul, sum] at this
  simp only [gap_eq_sup, sup_assoc] at this ⊢
  linarith

theorem hasSpans (Q : Surface K) : Q.HasSpans where
  exists_spans f k := f.exists_spans k
  layers {S p p' c U U' C C' η} f k k' u u' pos agree := by
    have P := log_pos f.fst
    obtain ⟨φ, w, -⟩ := Q.isPlace (v := (p, 1)) f.fst
    obtain ⟨N, -, ev⟩ := (Q.eventually_per c P (ε := η / 8) (by positivity)).exists
    obtain ⟨δ, d, ev⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ev
    refine ⟨δ * log p, mul_pos d P, fun a b a0 ab le b1 => ?_⟩
    have th := (@ev ((b - a) / log p) ⟨div_pos (sub_pos.2 ab) P, (div_le_iff₀ P).2 (by linarith)⟩).2 0
    have e := div_mul_cancel₀ (b - a) P.ne'
    have near {C U} (u : Q.Spans S p p' c C U) (i : ℕ × G) :=
      ((gap_mono_left ((inf_le_left (b := GaussianFoundations.Flag.ind (Q.horizontalVanishing p a))).trans le_sup_right) _).trans
        ((gap_le_d1 ..).trans (u.near (th i).1))).trans (c := (per 0 (log p) N ((b - a) / log p) i).mass * (η / 4))
        (by linarith [mul_le_mul_of_nonneg_left (th i).2 (th i).1.mass_pos.le])
    have half {C C' U U'} (k : Q.Small S C) (k' : Q.Small S C') (u : Q.Spans S p p' c C U) (u' : Q.Spans S p p' c C' U')
        (agree : ∀ σ, Q.Agree (p, 1) C C' σ η) : GaussianFoundations.Flag.excess (U ⊓ GaussianFoundations.Flag.ind (Q.horizontalVanishing p a) ⊔ GaussianFoundations.Flag.ind (Q.horizontalVanishing p b))
          (U' ⊓ GaussianFoundations.Flag.ind (Q.horizontalVanishing p a) ⊔ GaussianFoundations.Flag.ind (Q.horizontalVanishing p b)) 0 ≤ 3 / 2 * (b - a) * η := by
      have n := neutral_indic (eht_horizontalVanishing f.fst a)
      have x := (fills_ord (b := b) w (fun i => (th i).1) a0 (by dsimp only; linarith) (by linarith) .univ).gap_le_of_agree
        ((sum_per_univ fun i => (th i).1).trans e) (gap_ord_ord f.fst a0 ab.le (by linarith)).le
        (neutral_iff.1 (Q.neutral_ord f.fst) b) k k' (neutral_inf u.neutral n) (neutral_inf u'.neutral n)
        (sup_le inf_le_right inf_le_right) (fun i _ => near u i) (fun i _ => near u' i) fun _ _ => agree _
      have y : GaussianFoundations.Flag.excess (U' ⊓ GaussianFoundations.Flag.ind (Q.horizontalVanishing p a)) (GaussianFoundations.Flag.ind (Q.horizontalVanishing p b)) 0 = (b - a) * GaussianFoundations.Flag.excess (GaussianFoundations.Flag.shift (av C') 1) 0 0 := by
        simp only [gap_eq_integral, ← integral_const_mul, GaussianFoundations.Flag.inf_apply, GaussianFoundations.Flag.ind_apply, GaussianFoundations.Flag.zero_apply, GaussianFoundations.Flag.shift_apply]
        refine congrArg _ (funext fun t => ?_)
        split_ifs with _ n
        · simp [FiniteCoverTheory.Flags.exc_eq_zero_of_le, gap_of_le]
        · have := u'.gap_ord (t := t) a0 ab.le le_rfl (le_max_of_le_right (by linarith))
          rw [horizontalVanishing_of_nonpos f.snd le_rfl, inf_top_eq] at this
          simp [this, GaussianFoundations.excess_of_ge₂, gap_of_ge, rho]
        · simp [step_eq_bot k'.av_mem_Icc_neg_quarter_zero (sub_pos.2 (not_le.1 n))]
      rw [gap_of_ge ((anchor_nonneg (by norm_num)).trans (FiniteCoverTheory.Flags.InCap.shift k'.av_mem_Icc_neg_quarter_zero (s := 1)).1), GaussianFoundations.Flag.mean_shift, rate_one, GaussianFoundations.Flag.mean_zero] at y
      refine (gap_add_source ..).trans ?_
      rw [gap_of_le le_sup_right]
      linarith
    rw [d1_eq]
    linarith [half k k' u u' agree, half k' k u' u fun σ s h => (dist_comm ..).trans_le (agree σ s h)]

end FiniteCoverTheory.DivisibilityMarkings.Av.Surface
