import Gln.GaussianModel.FiniteCovers.Shadows.SmallSubspaces.HiddenFlag
import Gln.GaussianModel.FiniteCovers.Shadows.SmallSubspaces.BestApproximation
import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.Pairings
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.OperatorField

noncomputable section
namespace FiniteCoverTheory.Shadows
open GaussianFoundations _root_.GaussianFoundations.Flag GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Finset Filter Topology Fit
variable {k 𝕜 : Lin} [Tensor k] [Complete k] [Tensor 𝕜] [Complete 𝕜] {b n N d l : ℕ} {P : Spins} {a c p t ε γ : ℝ}

theorem exists_spins {A : Set Site} (c : A.Countable) : ∃ P : Spins, A ⊆ P.sites {0} := by
  have := c.to_subtype
  obtain ⟨u, i, n⟩ := Site.exists_new (ℕ × A) c
  exact ⟨⟨A, fun x => if x.1 = 0 then x.2 else u x, fun x y => by have := n x; have := n y; have := @i x y; grind⟩, fun s m => ⟨(0, ⟨s, m⟩), rfl, rfl⟩⟩

theorem pair_powers {y z : RankOneConstantFlag k} (h : IsWeight y) (h' : IsWeight z) (o : ∀ t, On (P.sites {0}) (y t)) (o' : ∀ t, On (P.sites {0}) (z t)) :
    ∀ d, pair (P.statePower y d) (P.statePower z d) = pair y z ^ d
  | 0 => by rw [Spins.statePower, Spins.statePower, show (const 1 : RankOneConstantFlag k) = ind ⊤ by ext1; simp [ind_apply, const_apply]; grind, pair_ind]; simp
  | d + 1 => by
    have c {X : k.Sub Unit} (o : On (P.sites {0}) X) : On (P.sites (.Iio d))ᶜ (P.copy d X) := On.mono (On.image o _) <| by
      rintro _ ⟨_, ⟨x, (e : _ = 0), rfl⟩, rfl⟩; simp [Spins.move, Spins.sites, Equiv.Perm.viaEmbedding_apply, e]
    rw [Spins.statePower, Spins.statePower, pair_times (P.isWeight_statePower h d) (P.isWeight_statePower h' d) 
      (h.map (.ofEmb (P.copy d))) (h'.map (.ofEmb (P.copy d)))
      (P.on_statePower h o d) (P.on_statePower h' o' d) (fun t => c (o t)) fun t => c (o' t), pair_powers h h' o o' d, pow_succ,
      (Map.isEmb_ofEmb _).pair]

theorem sum_meanOn_power {K : Lin} [Tensor K] (f : SitedFieldEmbedding k K) {ρ : RankOneConstantFlag k} {M : ℕ → K.Sub Unit} (st : IsState (P.sites {0}) ρ) (s : Steps b M)
    (o : ∀ j, On (P.sites {0}) (M j)) (le : d ≤ l) :
    ∑ u ∈ Icc 1 (b ^ d), (img f.toEmb (P.statePower ρ l)).meanOn (powerStep P b M d u) = (∑ u ∈ Icc 1 b, (img f.toEmb ρ).meanOn (M u)) ^ d := by
  obtain ⟨F, _, _, ⟨g⟩⟩ := exists_complete_ext K
  have e (y : RankOneConstantFlag k) X : (img f.toEmb y).meanOn X = (img (g.comp f).toEmb y).meanOn (g X) := by simp only [meanOn, ← g.rk_eq, Hom.map_inf]; rfl
  obtain ⟨w, sw⟩ := (s.lax g.toLax).exists_flag
  obtain ⟨v, sv, ev⟩ := sw.power P one_pos d
  simp only [one_pow, Flag.one_smul] at ev; subst ev
  have W : IsWeight w := ⟨_, sw.lawSupportedIn_Icc_of_steps⟩
  have ow t : On (P.sites {0}) (w t) := sw.eq t ▸ g.on (o _)
  have st' : IsState (P.sites {0}) (img (g.comp f).toEmb ρ) := ⟨fun t => (g.comp f).on (st.on t), st.bounded.imp fun _ h => h.map _, 
    (Map.isEmb_ofEmb _).toIsSpec.mean ρ |>.trans st.mean⟩
  simp only [e, map_powerStep]
  rw [← sv.pair, ← sw.pair, P.img_statePower st.bounded, P.pair_statePower st' ⟨fun t => On.mono (P.on_statePower W ow d t) (by
    rintro _ ⟨x, m, rfl⟩; simpa [Spins.sites] using m), _, _, P.lawSupportedIn_statePower sw.lawSupportedIn_Icc_of_steps le_rfl d⟩ le, pair_powers st'.bounded W st'.on ow]

namespace Fields
variable {Pt : Type} [TopologicalSpace Pt] {K : Pt → Lin} [∀ x, Tensor (K x)] (Φ : Fields 𝕜 K) (j : SitedFieldEmbedding 𝕜 k) (e : ∀ x, SitedFieldEmbedding k (K x))

def Raises (S : Set Pt) (p : ℝ) (x : Pt) : Prop :=
  ∀ (b n m : ℕ) (C : ℕ → ∀ x, (K x).Sub Unit) (X : ℕ → k.Sub Unit) (Y : ℕ → 𝕜.Sub Unit) (c a : ℝ), (∀ u, Φ.𝒜 (C u)) → Steps n X → 0 < c → c * n ≤ m →
    (∀ (l : ℕ) W, c * score n X (j W) - (l - 2) * rk W ≤ c * score n X (j (Y l)) - (l - 2) * rk (Y l)) →
      (∀ᶠ y in 𝓝 x, y ∈ S → a ≤ c * ∑ u ∈ Icc 1 n, score b (C · y) (e y (X u))) → p * a ≤ ∑ l ∈ range m, score b (C · x) (Φ.e x (Y l))

variable {Φ j e} {S : Set Pt} {x : Pt} {C M μ : ℕ → ∀ x, (K x).Sub Unit} {X : ℕ → k.Sub Unit} {w : RankOneConstantFlag k}

theorem sum_meanOn_stair {K : Lin} [Ranked K] (s : IsCeilStepFlag n X w) (f : Emb k K) (c0 : 0 ≤ c) (b) (C : ℕ → K.Sub Unit) :
    ∑ u ∈ Icc 1 b, (img f (c • w)).meanOn (C u) = c * ∑ u ∈ Icc 1 n, score b C (f (X u)) := by
  simp only [img, Flag.map_smul, meanOn_mul c0, (s.map _).meanOn, ← mul_sum, score]; rw [sum_comm]; simp [inf_comm]

theorem Raises.pair (r : Φ.Raises j e S p x) (m : ∀ u, Φ.𝒜 (C u)) (s : IsCeilStepFlag n X w) (c0 : 0 < c)
    (h : ∀ᶠ y in 𝓝 x, y ∈ S → a ≤ ∑ u ∈ Icc 1 b, (img (e y).toEmb (c • w)).meanOn (C u y)) :
    p * a ≤ ∑ u ∈ Icc 1 b, (img (Φ.e x).toEmb (shadowOver j (c • w))).meanOn (C u x) := le_of_forall_pos_le_add fun δ d0 => by
  obtain ⟨q, q0, eq⟩ : ∃ q > 0, q * δ = 3 * b + 1 := ⟨(3 * b + 1) / δ, by positivity, by field_simp⟩
  have qc := mul_pos q0 c0
  have k := r b n _ C X (fun l => shadowOver j w ((l - 2) / (q * c))) (q * c) (q * a) m s.toSteps qc (Nat.le_ceil _) (fun l W => by
    have := mul_le_mul_of_nonneg_left ((isShadow_shadowOver j s.lawSupportedIn_Icc_of_steps).max ((l - 2) / (q * c)) (j.range_self W)) qc.le
    simpa [s.meanOn, mul_sub (q * c), ← mul_assoc, mul_div_cancel₀ _ qc.ne'] using this)
    (h.mono fun y h i => by grw [h i, sum_meanOn_stair s _ c0.le, mul_assoc])
  have g (W : (K x).Sub Unit) : ∑ l ∈ range ⌈q * c * n⌉₊, rk (W ⊓ Φ.e x (shadowOver j w ((l - 2) / (q * c)))) ≤
      q * (img (Φ.e x).toEmb (shadowOver j (c • w))).meanOn W + 3 := by
    refine le_trans (le_of_eq ?_) ((score_le_meanOn_and_meanOn_le (y := ((q * c) • img (Φ.e x).toEmb (shadowOver j w)).shift 3) ?_ ⌈q * c * n⌉₊ W).1.trans ?_)
    · simp [score, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Flag.smul_apply, qc, inf_comm, show ∀ l : ℝ, 1 + l - 3 = l - 2 by grind]
    · simp [Flag.smul_apply, qc, lawSupportedIn_Ici_iff.1 ((lawSupportedIn_shadowOver j s.lawSupportedIn_Icc_of_steps).mono (T := .Ici (-3 / (q * c))) fun _ m =>
        (div_nonpos_of_nonpos_of_nonneg (by simp) qc.le).trans m.1)]
    · rw [← pair_ind, pair_shift_left, pair_ind, mean_ind, shadowOver_smul j s.lawSupportedIn_Icc_of_steps c0.le]
      simp only [img, Flag.map_smul, meanOn_mul, c0.le, qc.le]; linarith [rk_le_one W]
  unfold score at k; grw [sum_comm, g] at k
  simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at k
  exact le_of_mul_le_mul_left (by linarith) q0

variable (cl : ApproximateModules.Closed 𝕜) (p0 : 0 < p)
include cl p0

theorem Raises.frequently (r : Φ.Raises j e S p x) (m : ∀ u, Φ.𝒜 (M u)) (sm : ∀ y, Steps b (M · y)) (t0 : 0 ≤ t) (e0 : 0 ≤ ε)
    (h : ∀ᶠ y in 𝓝 x, ∀ X, score b (M · y) (Φ.e y X) ≤ t * rk X + ε) (s : Steps N X) (one : X 1 = ⊤) :
    ∃ᶠ y in 𝓝 x, y ∈ S ∧ ∑ u ∈ Icc 1 N, score b (M · y) (e y (X u)) < score N X ⊤ * (t + (N * ε + 1)) := fun big => by
  obtain ⟨w, sw⟩ := s.exists_flag
  choose A ca oa using fun u => Φ.𝒜.exists_support (m u)
  obtain ⟨B, cb, ob⟩ := exists_on_family X
  obtain ⟨P, sub⟩ := exists_spins ((Set.countable_iUnion ca).union cb)
  have o u y : On (P.sites {0}) (M u y) := On.mono (oa u y) ((Set.subset_iUnion A u).trans (Set.subset_union_left.trans sub))
  have sc : w.LawSupportedIn (.Icc 1 N) := lawSupportedIn_Icc_iff.2 ⟨by simp [sw.eq, one], (lawSupportedIn_Icc_iff.1 sw.lawSupportedIn_Icc_of_steps).2⟩
  have mean : 1 ≤ w.mean ∧ w.mean ≤ N := by simpa using sc.mean_mem
  have m0 := one_pos.trans_le mean.1; have c0 := inv_pos.2 m0
  have sc : (w.mean⁻¹ • w).LawSupportedIn (.Icc w.mean⁻¹ (N * w.mean⁻¹)) := by
    rw [lawSupportedIn_Icc_iff] at sc ⊢; simp only [Flag.smul_apply, c0, div_self c0.ne']; exact ⟨sc.1, fun _ l => sc.2 _ ((lt_div_iff₀ c0).2 l)⟩
  have st : IsState (P.sites {0}) (w.mean⁻¹ • w) := ⟨fun t => by simp only [Flag.smul_apply, c0, sw.eq]; exact On.mono (On.inr (ob _)) sub,
    ⟨_, sc.mono (Set.Icc_subset_Icc_left c0.le)⟩, by simp only [mean_smul, c0.le, inv_mul_cancel₀ m0.ne']⟩
  obtain ⟨d, lt⟩ := exists_pow_lt_of_lt_one p0 ((div_lt_one (by positivity)).2 (by linarith) : (t + (N * ε + 1 / 2)) / (t + (N * ε + 1)) < 1)
  obtain ⟨l, up, dl⟩ := ((Φ.power_le cl m sm (o · x) h c0 (le_mul_of_one_le_left c0.le (mean.1.trans mean.2))
    ((eventually_gt_atTop 0).mono fun l => ApproximateModules.exchangeable_shadow j st sc c0) (c := N * ε + 1 / 2)
      (by rw [mul_div_cancel_right₀ _ c0.ne']; linarith) d).and (eventually_ge_atTop d)).exists
  obtain ⟨v, sv, ev⟩ := sw.power P c0 l
  have mem (d u : ℕ) : Φ.𝒜 fun y => powerStep P b (M · y) d u := by
    induction d generalizing u with
    | zero => by_cases h : u ≤ 1 <;> simp only [powerStep, h]; exacts [Φ.𝒜.top, Φ.𝒜.bot]
    | succ d ih => exact Φ.𝒜.finsetSup fun _ _ => Φ.𝒜.inf (ih _) (Φ.𝒜.perm_mem _ (m _))
  have low := r.pair (a := (t + (N * ε + 1)) ^ d) (b := b ^ d) (mem d) sv (pow_pos c0 l) <| big.mono fun y k i => by
    rw [← ev, sum_meanOn_power _ st (sm y) (o · y) dl, sum_meanOn_stair sw _ c0.le]; gcongr
    rw [le_inv_mul_iff₀ m0, ← meanOn_top, sw.meanOn]; exact not_lt.1 fun l => k ⟨i, l⟩
  rw [← ev] at low; rw [div_pow, div_lt_iff₀ (by positivity)] at lt; linarith

theorem exists_le (eq : ∀ x (Y : 𝕜.Sub Unit), e x (j Y) = Φ.e x Y) {V : Set Pt} (v : IsOpen V) (ne : V.Nonempty) (r : ∀ x ∈ V, Φ.Raises j e S p x)
    (m : ∀ u, Φ.𝒜 (μ u)) (sm : ∀ y, Steps n (μ · y)) (s : Steps N X) (one : X 1 = ⊤) (h : ∀ Y, score N X (j Y) ≤ score N X ⊤ * rk Y + γ) :
    ∃ y ∈ S, ∑ u ∈ Icc 1 N, score n (μ · y) (e y (X u)) ≤ score N X ⊤ * score n (μ · y) ⊤ + n * γ + N * (2 * N + 2) := by
  let f (q : V × {B : ℕ → 𝕜.Sub Unit // Steps n B}) := net n (μ · q.1) fun l => Φ.e q.1 (q.2.1 l)
  have : Nonempty (V × {B : ℕ → 𝕜.Sub Unit // Steps n B}) := ne.elim fun x m => ⟨⟨x, m⟩, _, steps_cumulativeSteps n ⊥⟩
  have bdd : BddAbove (.range f) := ⟨∑ _ ∈ range n, (n : ℝ), Set.forall_mem_range.2 fun q => sum_le_sum fun l _ =>
    (sub_le_self _ (mul_nonneg (by positivity) (rk_nonneg _))).trans (by grw [score_le_mul_rank, rk_le_one, mul_one])⟩
  obtain ⟨⟨⟨x, xv⟩, B, sb⟩, good⟩ := exists_lt_of_lt_ciSup (sub_one_lt (⨆ q, f q))
  have cont : Continuous fun y => net n (μ · y) fun l => Φ.e y (B l) := continuous_finsetSum _ fun l _ =>
    (continuous_finsetSum _ fun u _ => Φ.continuous (Φ.𝒜.inf (m u) (Φ.const _))).sub ((Φ.continuous (Φ.const _)).const_mul _)
  have best : ∀ᶠ y in 𝓝 x, ∀ B', Steps n B' → (∀ l, (Φ.e y).range (B' l)) → net n (μ · y) B' ≤ net n (μ · y) (fun l => Φ.e y (B l)) + 1 := by
    filter_upwards [v.mem_nhds xv, (cont.tendsto x).eventually_const_lt good] with y yv l B' s k
    choose B'' k using fun l => (SitedFieldEmbedding.range_apply _).1 (k l)
    have := le_ciSup bdd ⟨⟨y, yv⟩, B'', s.of_emb (Φ.e y).toEmb k⟩
    rw [← funext k]; exact this.trans (by linarith)
  choose Q compl using fun l => Laurent.exists_isCompl_of_richOperatorField cl.rich (B (l + 1))
  have c {F : Lin} (φ : Hom 𝕜 F) l : IsCompl (φ (B (l + 1))) (φ (Q l)) :=
    .of_eq (by rw [← Hom.map_inf, (compl l).inf_eq_bot, Lax.map_bot]) (by rw [← Hom.map_sup, (compl l).sup_eq_top, Lax.map_top])
  have sb' y := sb.lax (Φ.e y).toLax
  have rank (W : k.Sub Unit) : rk (graded n (j <| B ·) (j <| Q ·) fun _ => W) = rk W := by rw [rk_graded (sb.lax j.toLax) (c j.toHom), sum_lift (sb.lax j.toLax)]
  obtain ⟨y, ⟨i, lt⟩, best⟩ := ((r x xv).frequently cl p0 (M := fun u y => rest n (Φ.e y <| B ·) (Φ.e y <| Q ·) (μ · y) u) (t := n) (ε := 2)
    (fun u => by unfold rest graded Fit.lift; exact Φ.𝒜.finsetSup fun l _ => Φ.𝒜.inf (Φ.𝒜.sup (Φ.𝒜.inf (m _) (Φ.const _)) (Φ.const _)) (Φ.const _))
    (fun y => steps_rest (sb' y) (c _) (sm y)) n.cast_nonneg zero_le_two (best.mono fun y best W => by
      have k := score_rest_le_add_net_sub (sb' y) (c (Φ.e y).toHom) (sm y) (Φ.e y W)
      have := best _ (steps_cumulativeSteps n fun l => lift (Φ.e y <| B ·) (l - 1) (Φ.e y W)) fun l =>
        (SitedFieldEmbedding.range_apply _).2 ⟨cumulativeSteps n (fun l => lift B (l - 1) W) l, by unfold cumulativeSteps; split <;> simp [Fit.lift]⟩
      rw [Emb.rk_eq] at k; linarith [rk_le_one W])
    (steps_graded (X := fun u _ => X u) (sb.lax j.toLax) (c j.toHom) (fun _ => s.anti) (fun _ _ => s.top) fun _ l _ => s.bot l)
    (eq_of_le_of_rk_le le_top (by rw [rank, one]))).and_eventually best |>.exists
  refine ⟨y, i, ?_⟩
  have mean := mean_le (sb' y) fun B' s k => best B' s fun l => by obtain k | k := k l <;> rw [k]; exacts [Class.top _, SitedFieldEmbedding.range_self ..]
  have low := (sum_le_sum (s := Icc 1 N) fun u _ => le_score_rest_graded (sb' y) (c (Φ.e y).toHom) (sm y) (e y (X u))).trans
    (le_trans (by simp [graded, Fit.lift, eq]) lt.le)
  have tot : ∑ u ∈ Icc 1 N, rk (X u) = score N X ⊤ := by simp [score]
  have fit : ∑ u ∈ Icc 1 N, score n (Φ.e y <| B ·) (e y (X u)) ≤ score N X ⊤ * score n (Φ.e y <| B ·) ⊤ + n * γ := by
    refine le_trans (le_of_eq ?_) ((sum_le_sum (s := Icc 1 n) fun l _ => h (B l)).trans (by simp [sum_add_distrib, ← mul_sum, score]))
    unfold score; rw [sum_comm]; simp only [← eq, ← Hom.map_inf, Emb.rk_eq, inf_comm]
  rw [score] at low; simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, inf_top_eq, rank, Emb.rk_eq, tot] at low
  have : score N X ⊤ * (2 * N + 2) ≤ N * (2 * N + 2) := by grw [score_le_mul_rank, rk_le_one, mul_one]
  linarith [mul_le_mul_of_nonneg_left mean (integralFlag_score_nonneg N X ⊤)]

end Fields
end FiniteCoverTheory.Shadows
