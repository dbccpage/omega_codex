import Gln.GaussianModel.AllRanks.HodgeSign.StandardDivisorComparison
import Gln.GaussianModel.AllRanks.Chart.Explicit

namespace Grand.HodgeSignConclusion

open Limit Tube Entry Ample Filter Grand.HodgeSignConclusion.Frame

open scoped SchwartzMap

variable {n d : ℕ} [HasField n] {P ι : Type} [Setting n P] {R R' r ρ : ι → ℝ} {φ : ι → 𝓢(Euc (Fin n), ℝ)} {N : ι → Window} {e : ι → P → ℝ}

def Slow (R R' : ι → ℝ) : Prop := ∀ l : ℕ, ∃ M, ∀ i, big (R' i) ^ l ≤ M * big (R i)

theorem Slow.bounded (h : Slow R R') : Bounded R R' := (h 1).elim fun M l => .of_le_mul_big M 1 fun i => (abs_le_big _).trans (by simpa using l i)

theorem Slow.geometric (h : Slow R R') {f : ι → ℝ} (b : Bounded R' f) (l : ℕ) : ∃ M, ∀ i, f i ≤ M * big (R i) ^ (l + 1) := by
  obtain ⟨C, a⟩ := b.exists_le
  obtain ⟨M, b⟩ := h C
  exact ⟨|M|, fun i => (a i).trans ((b i).trans (mul_le_mul (le_abs_self _) (le_self_pow₀ (one_le_big _) l.succ_ne_zero) (big_pos _).le (abs_nonneg _)))⟩

namespace Base

variable (B : Base P) (S : ℕ)

theorem thin_stay (b : Bounded R r) (U : ι → Set P) :
    ∀ᶠ T in atTop, Thin R U (fun i p => z p + B.frame.reach T R i p) fun i p => z p + stay (.sym B.M) (r i) (chain p) :=
  b.exists_le.elim fun C l => (eventually_ge_atTop C).mono fun _ a =>
    .of_nonneg (fun _ p => add_nonneg (z_nonneg p) stay_nonneg) fun i _ => add_le_add le_rfl (stay_mono ((l i).trans (big_pow_le _ a)))

theorem thin_at {u : ι → P → ℝ → ℝ} {U : ι → Set P} {τ : ι → P → ℝ} (h : ThinAt R (.sym B.M) N r u)
    (c : ∀ i, ∀ p ∈ U i, τ i p ∈ (chain p).times (N i).mod ∧ Central (r i) ((chain p).ball (N i) (τ i p))) :
    ∀ᶠ T in atTop, Thin R U (fun i p => z p + B.frame.reach T R i p) fun i p => u i p (τ i p) :=
  let ⟨_, _, a, b, l⟩ := h
  (B.thin_stay a U).mono fun _ => (Thin.intro a b fun i p m => l i p _ (c i p m).1 (c i p m).2).trans

variable (R) in
theorem reg_of_standard : ∃ r₀ : ι → ℝ, Bounded R r₀ ∧ ∀ {β ψ : 𝓢(Euc (Fin n), ℝ)} {r} {H u : ι → P → ℝ}, Shape β ψ → Standard R (.sym B.M) ψ r H →
    (∀ i, r₀ i ≤ r i) → BoundedSize R u → (∀ i, Dominates (H i) (u i)) → Reg (B.frame.standard S R) u := by
  obtain ⟨r₀, τ, b, c, h⟩ := B.dictionary S R
  refine ⟨r₀, b, fun {β ψ r H u} s ⟨sH, _, _, ρ, ba, bb, bρ, lρ, t⟩ l su d => ?_⟩
  obtain ⟨T, h, t⟩ := (h.and (B.thin_at t fun i p m => (c i p m).imp_right (· _ (l i)))).exists
  exact reg_mono std_le (h s ba bb bρ (fun i => (l i).trans (lρ i).2) (thin_majorant_iff.2 sH) t (thin_majorant_iff.2 su) d)

variable (R) in
def Covered (F : ∀ i, AtomicBall n (N i) → ℝ) (I : ι → P → ℝ → ℝ) : Prop := ∀ ⦃χ⦄ ⦃ψ : 𝓢(Euc (Fin n), ℝ)⦄ ⦃r⦄, Basic R N χ → (∀ u, 0 ≤ ψ u) → 0 < ψ 0 →
  Bounded R r → IsAmple R (.sym B.M) ψ r χ I fun i p => (chain p).total (N i) fun b => χ i b * F i b

theorem near_total {W F : ∀ i, AtomicBall n (N i) → ℝ} {I} (h : Exceptional R N W) (c : B.Covered R F I) (m : Mild R e)
    (eq : e = fun i p => (chain p).total (N i) fun b => W i b * F i b) : Near (B.frame.standard S R) e ∧ (B.frame.tubular S R).Mem e := by
  obtain ⟨ψ, s, ψ0, ψ1⟩ := exists_shape n
  obtain ⟨r₀, b₀, reg⟩ := B.reg_of_standard R S
  obtain ⟨r, br, hr⟩ := h.height
  obtain ⟨H, u, sH, su, d, t, neg⟩ := c h.basic ψ0 ψ1 (b₀.max (((Bounded.const (n : ℝ)).add (h.size.of_nonneg (fun _ => Nat.cast_nonneg _) fun i => den_le_size _)).mul br))
  have W0 (i) : W i 0 = 0 := by_contra fun ne => by have : 0 = n := (hr i 0 ne).rank_eq; have := HasField.pos n; omega
  have neg : Thin R all 0 fun i p => e i p - u i p := ((thin_zero_iff.2 neg).mono fun i p _ t _ ne =>
    ⟨t, le_rfl, central_of_height (hr i _ (W0 i ▸ ne)) le_sup_right⟩).neg.congr (by simp [eq])
  choose! τ a b using fun i (p : P) (m : chain p ∈ Omega (N i) (r i)) => m
  refine ⟨⟨m, u, reg s sH (fun _ => le_sup_left) su d, neg⟩, ?_⟩
  refine (B.thin_at (U := fun i => chain ⁻¹' Omega (N i) (r i)) t fun i p m => ⟨a i p m, central_of_height (b i p m) le_sup_right⟩).mono fun T t =>
    (Thin.union (S' := fun i => (chain ⁻¹' Omega (N i) (r i))ᶜ) ((t.add neg.of_zero.on).congr (by simp [W0])) (.of_eq_zero fun i p m => ?_)).mono (by simp)
  rw [eq]
  exact (total_congr (W' := 0) (by simp [W0]) fun t a => mul_eq_zero_of_left (by_contra fun ne => m ⟨t, a, hr i _ ne⟩) _).trans (by simp [Chain.total])

theorem near_weight {W : ∀ i, AtomicBall n (N i) → ℝ} (h : Exceptional R N W) :
    (Near (B.frame.standard S R) fun i p => (chain p).total (N i) (W i)) ∧ (B.frame.tubular S R).Mem fun i p => (chain p).total (N i) (W i) :=
  B.near_total S (F := 1) (I := fun _ _ t => t) h (fun _ _ _ a b c d => by simpa using a.ample_total P _ b c d) (h.basic.bounded_total P) (by simp)

theorem near_exceptional (h : IsExceptional R' e) (s : Slow R R') : Near (B.frame.standard S R) e ∧ (B.frame.tubular S R).Mem e := by
  have m := h.tame.trans s.bounded
  cases h with
  | total h => exact B.near_weight S (h.reindex id s.bounded)
  | half h f b => exact B.near_total S (h.reindex id s.bounded) (fun _ _ _ a p q r => a.ample_half P _ p q r f Bounded.self.big fun l => s.geometric (b l) l) m rfl
  | hodge h b => exact B.near_total S (h.reindex id s.bounded) (fun _ _ _ a p q r => a.ample_hodge P _ p q r fun l => (b l).trans s.bounded) m rfl

section

variable {M : ι → ℕ} [∀ i, NeZero (M i)] {k : ι → ℤ} (bM : Bounded R fun i => (M i : ℝ)) (bk : Bounded R fun i => (11 / 10 : ℝ) ^ (k i).natAbs)
include bM bk

theorem good_total {F : ∀ i, AtomicBall n (.sym (M i)) → ℝ} {I} (c : B.Covered R F I) (est : ∀ r, Bounded R r → ∃ J : ι → ℝ, Bounded R J ∧ ∀ i (p : P) τ,
      Anchor (r i) (exactCut (.sym (M i)) (k i) 0) (chain p) τ →
      |((chain p).total _ fun b => exactCut _ (k i) 0 b * F i b) - I i p τ| ≤ J i * (z p + stay (.sym (M i)) (r i) (chain p))) :
    (B.frame.good S R).Mem fun i p => (chain p).total _ fun b => exactCut _ (k i) 0 b * F i b := by
  obtain ⟨ψ, s, ψ0, ψ1⟩ := exists_shape n
  obtain ⟨r₀, b₀, reg⟩ := B.reg_of_standard R S
  obtain ⟨r₁, b₁, h₁⟩ := B.both_star S bM bk
  obtain ⟨r₂, τ, b₂, h₂⟩ := B.anchors S bM bk
  obtain ⟨J, bJ, hJ⟩ := anchor_of_height n
  have bs : Bounded R fun i => ((Window.sym (M i)).size : ℝ) := by simpa using bM.pow 2
  obtain ⟨H, u, sH, su, d, t, neg⟩ := c (basic_basicCut (a := fun _ => 0) bs (b₁.max bk) bk (.const _)) ψ0 ψ1 (b₀.max ((b₂.pow 2).max ((bJ.app b₁).big.max b₁ |>.pow 2)))
  simp only [basicCut_origin (n := n) (by have := HasField.pos n; omega), one_mul] at t neg
  have ex {i t} {c : Chain n} (m : c ∈ Omega (.sym (M i)) (r₁ i)) :=
    (inReach_of_le (n := n) (le_max_right (r₁ i) ((11 / 10) ^ (k i).natAbs))).basicCut_eq (t := t) (Omega_mono (le_sup_left.trans le_reach) m)
  have neg : Thin R (fun i => chain ⁻¹' Omega (.sym (M i)) (r₁ i)) 0 fun i p => ((chain p).total _ fun b => exactCut _ (k i) 0 b * F i b) - u i p := by
    refine ((thin_zero_iff.2 neg).mono fun i p m t mt ne => ?_).neg.congr_on fun i p m => ?_
    · rw [ex m mt] at ne
      obtain ⟨t₀, m₀⟩ := m
      have a := (hJ (h₁ i).1 (h₁ i).2.1 m₀).mono ((le_big _).trans (le_max_left _ (r₁ i)))
      rcases le_total t₀ t with l | l
      · have s := m₀.2.shapeLE.mono (le_max_right (big (J (r₁ i))) _)
        exact ⟨t₀, l, central_of s.spaced a.size a.radius (.inl s.spans) (by simp)⟩
      rcases a.apart mt (by simpa [l] using ne) with s | s
      exacts [⟨t, le_rfl, central_of s.shapeLE.spaced a.size ((spread_mono _ l).trans a.radius) (.inl s.shapeLE.spans) (by simp)⟩,
        ⟨t, le_rfl, central_of s.1 a.size ((spread_mono _ l).trans a.radius) (.inr s.2) (by simp)⟩]
    · rw [neg_sub, sub_left_inj]
      exact total_congr (by rw [basicCut_origin (chain p).dim_ne_zero, (h₁ i).1.zero (chain p).dim_ne_zero]) fun t mt => by rw [ex m mt]
  refine ⟨u, reg s sH (fun _ => le_sup_left) su d, neg.mono fun i => (h₁ i).2.2.1, ?_⟩
  obtain ⟨K, bK, hK⟩ := est r₂ b₂
  obtain ⟨C, hC⟩ := exists_heightLE_timeChange n
  refine ((B.thin_at t fun i p m => ⟨(h₂ i p m).1.mem, (h₂ i p m).2 _ (by simp)⟩).and (B.thin_stay ((b₂.max (bs.max (.const ((Window.sym B.M).size : ℝ)))).big.pow C)
    fun i => {p ∈ B.frame.both S R i | 0 < z p})).mono fun T ⟨t, t'⟩ => (neg.of_zero.union
      (((Thin.of_le_mul bK fun i p m => hK i p _ (h₂ i p m.1).1).trans (t'.le fun i p m => ?_)).sub (t.mono fun _ _ m => m.1)).congr).mono fun i p m => ?_
  · rw [abs_of_nonneg (add_nonneg (z_nonneg p) stay_nonneg), add_le_add_iff_left, stay_eq, stay_eq]
    refine MeasureTheory.measureReal_mono (fun t a => ⟨mem_times_of_pos m.2 _ _, ?_⟩) volume_heights
    rw [← (chain p).timeChange_eq_of_z_pos (M i) B.M m.2 t]
    exact hC (.sym (M i)) (.sym B.M) _ (two_le_big _) (le_trans (by simp) (le_big _)) (le_trans (by simp) (le_big _)) _ t a.1 (a.2.mono (le_sup_left.trans (le_big _)))
  · obtain ⟨t, a, b⟩ := (h₁ i).2.2.2 p m
    exact (z_nonneg p).eq_or_lt'.imp (fun s => ⟨t, a, b.heightLE ((isSharp_of_z s _ _).blurLE (zero_le_one.trans b.one_le))⟩) (⟨m, ·⟩)

theorem good_hodge (b : ∀ l, Bounded R fun i => Schwartz.size l (φ i)) : (B.frame.good S R).Mem fun i p => Tube.hodge (exactCut (.sym (M i)) (k i) 0) (φ i) (chain p) :=
  let ⟨l, _, bJ, h⟩ := anchor_hodge n
  B.good_total S bM bk (fun _ _ _ a p q r => a.ample_hodge P _ p q r b) fun _ br => ⟨_, (bJ.app br).mul (b l), fun i _ _ a => (h a (φ i)).2⟩

theorem good_half {θ : ι → Test (Fin n) ℝ} (d : ∀ i, (θ i).level ∣ M i) (br : Bounded R r) (g : ∀ l, ∃ K, ∀ i, (θ i).seminorm l ≤ K * r i ^ (l + 1)) :
    ((B.frame.good S R).Mem fun i p => half (exactCut (.sym (M i)) (k i) 0) (θ i) (chain p)) ∧
    (B.frame.good S R).Mem fun i p => (chain p).G (θ i) - half (exactCut (.sym (M i)) (k i) 0) (θ i) (chain p) := by
  obtain ⟨l, _, bJ, h⟩ := anchor_half n
  have b (l) : Bounded R fun i => (θ i).seminorm l := (g l).elim fun K => ((Bounded.const K).mul (br.pow _)).of_nonneg fun _ => Test.seminorm_nonneg _ _
  have f (i) := Window.fits_of_level (N := .sym (M i)) (d i) (d i)
  have := B.good_total S bM bk (fun _ _ _ a p q r => a.ample_half P _ p q r f br g) fun _ br => ⟨_, (bJ.app br).mul (b l), fun i _ _ a => (h a (f i)).2⟩
  exact ⟨this, .sub ⟨_, reg_unit (sized_G bM d b) fun _ => G_mem_units _, .of_eq_zero (by simp), .of_forall fun _ => .of_eq_zero (by simp)⟩ this⟩

theorem good_avg (ψ : 𝓢(Euc (Fin n), ℝ)) (b : Bounded R ρ) (o : ∀ i, 1 ≤ ρ i) : (B.frame.good S R).Mem fun i p =>
    (chain p).G (Test.cell (stretch (ρ i) ψ) 0 (M i : ℚ)⁻¹) - half (exactCut (.sym (M i)) (k i) 0) (Test.cell (stretch (ρ i) ψ) 0 (M i : ℚ)⁻¹) (chain p) := by
  refine (B.good_half S bM bk (fun i => Test.level_cell_inv_dvd _ (zero_mem _) dvd_rfl) (((Bounded.const 1).add b).mul (.const 2)) fun l => ⟨Schwartz.size l ψ, fun i => ?_⟩).2
  have p := zero_lt_one.trans_le (o i)
  have := Schwartz.size_nonneg l ψ
  grw [Test.seminorm_cell_le, size_stretch_le (f := ψ) (a := 0) p fun u => by rw [stretch_apply p.ne', sub_zero], inv_le_one_of_one_le₀ (o i), norm_zero, add_zero,
    one_add_one_eq_two, mul_comm]
  gcongr <;> linarith

omit bM bk in
theorem thin_hodge (M : ι → ℕ) [∀ i, NeZero (M i)] (k : ι → ℤ) (b : ∀ l, Bounded R fun i => Schwartz.size l (φ i)) :
    (Bounded R fun i => φ i 0) ∧ Thin R (B.frame.both S R) (fun _ => z') fun i p =>
      Tube.hodge (exactCut (.sym (M i)) (k i) 0) (φ i) (chain p).mirror - φ i 0 * Tube.hodge (exactCut (.sym (M i)) (k i) 0) (Entry.round _ 1) (chain p).mirror := by
  have b0 : Bounded R fun i => φ i 0 := (b 0).of_le fun i => by simpa using Schwartz.apply_le_size (φ i) 0 0
  obtain ⟨l, C, h⟩ := hodge_sub_le n
  refine ⟨b0, .of_le_mul (((Bounded.const C).mul (((b l).add (b0.neg.norm.mul (.const _))).of_nonneg (fun i => Schwartz.size_nonneg l (φ i + -φ i 0 • Entry.round _ 1))
    fun i => (Schwartz.size_add_le ..).trans_eq (congrArg _ (Schwartz.size_smul ..)))).mul (.const 4)) fun i p m => ?_⟩
  exact (h (cut_exact n _ _) (by simpa using inTube_of_both m) _ _ (isBump_round one_pos).zero).trans_eq (mul_assoc ..).symm

end

variable (R) in
theorem exists_first : ∃ a, Reg (B.frame.standard S R) a ∧ ((B.frame.tubular S R).Mem fun i p => a i p - B.frame.x p) ∧
    ∀ {ξ η : Class P}, Hodge B.M ξ η → S = 1 → Negligible R fun i => cls (a i) * ξ - cls (z : P → ℝ) * η := by
  obtain ⟨a, r, e, t⟩ := B.good_hodge S (R := R) (M := fun _ => B.M) (k := fun _ => 0) (φ := fun _ => Entry.round _ 1) (.const _) (.const _) fun _ => .const _
  refine ⟨a, r, t.neg.congr fun _ _ => (neg_sub ..).symm, ?_⟩
  rintro ξ η h rfl
  obtain ⟨u, m, eu, neg⟩ := h.first (R := R) (φ := fun _ => Entry.round _ 1) 1 fun _ => .const _
  refine (neg.sub (h.vertical (m.sub r.mild) (e.of_zero.congr_on fun i p m => by rw [eu i p m]))).congr fun i => ?_
  rw [cl_sub (m.tame i) (r.mild.tame i), (isBump_round one_pos).zero, Complex.ofReal_one, one_smul]
  ring

variable (R) in
theorem exists_second : ∃ b v, Reg (B.frame.standard S R) b ∧ (B.frame.null R).Mem v ∧ ((B.frame.tubular S R).Mem fun i p => b i p - B.frame.x (mirror p) - v i p) ∧
    ∀ {ξ η : Class P}, Hodge B.M ξ η → S = 1 → Negligible R fun i => cls (b i) * ξ + cls (z' : P → ℝ) * η := by
  obtain ⟨ψ, s, -⟩ := exists_shape n
  obtain ⟨w, bw, o, hw⟩ := B.dual_half S R
  obtain ⟨φ, bφ, e, tφ⟩ := hw s (fun _ => le_rfl) bw
  obtain ⟨v, nv, tv⟩ := B.null_hodge S bφ
  obtain ⟨b, r, eb, t⟩ := B.good_avg S (M := fun _ => B.M) (k := fun _ => 0) (.const _) (.const _) ψ bw o
  have one (i) : 1 ≤ φ i 0 := by rw [e, (isBump_round one_pos).zero, mul_one]; exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (mod_cast NeZero.one_le) (o i))
  have ne (i) := (zero_lt_one.trans_le (one i)).ne'
  have c := Bounded.inv_of_le (R := R) one_pos one
  refine ⟨_, _, r.smul c, nv.smul c, (((tubular_mem_of_tubularBound (T := 0) ((tφ.add tv).trans tubular_const_z)).sub t).smul c).congr fun i p => ?_, ?_⟩
  · rw [dualHalf]
    linear_combination B.frame.x (mirror p) * inv_mul_cancel₀ (ne i)
  rintro ξ η h rfl
  obtain ⟨u, m, eu, neg⟩ := h.second 1 bφ
  refine (negligible_smul c.ofReal (neg.add (h.vertical (r.mild.sub m) (((tφ.mono fun _ => Set.subset_union_left).sub eb.of_zero).congr_on fun i p m => ?_)))).congr fun i => ?_
  · rw [eu i p m, dualHalf]; ring
  · rw [cl_sub (r.mild.tame i) (m.tame i), cls_real_mul, sub_mul, smul_mul_assoc]
    match_scalars <;> simp [ne]

variable (R) in
theorem ample : B.frame.Ample S R where
  cover T := by
    obtain ⟨a, b⟩ := B.near_weight S (exceptional_cover (R := R) (N := fun _ => .sym B.M) (.const _) ((Bounded.const 2).mul (Bounded.self.big.pow T)))
    exact ⟨_, a, b, fun i p => (stay_le_sum B.three _ _).trans (total_cover B.three _ _).ge⟩
  first := (B.exists_first R S).imp fun _ h => ⟨h.1, tubular_le_weak h.2.1⟩
  second := (B.exists_second R S).imp fun _ ⟨_, a, b, c, _⟩ => ⟨a, ((tubular_le_weak c).add (.of_forall fun _ => weak_of_null b)).congr⟩

theorem plain_exact (h : IsExact R' e) (s : Slow R R') : B.frame.Plain S R e := by
  cases h with
  | fibre => exact plain_of_near (reg_mono (std_le (T := 0)) reg_z).near (.of_forall fun _ => weak_of_tubularBound tubular_const_z)
  | @half M _ k θ bM bk d b =>
    have b' (l) : Bounded R' fun i => (Test.mirror (θ i)).seminorm l := by
      obtain ⟨m, C, p, h⟩ := Test.gauge_mirror_le (Fin n) l
      refine ((Bounded.const C).mul ((bM.pow m).mul (b m))).of_nonneg (fun _ => Test.seminorm_nonneg _ _) fun i => ?_
      grw [← Test.gauge_le (d i) (NeZero.ne _) le_rfl, ← h]
      exact le_mul_of_one_le_left (Test.seminorm_nonneg _ _) (one_le_pow₀ (mod_cast Test.level_pos _))
    refine ⟨_, _, (B.good_half S (bM.trans s.bounded) (bk.trans s.bounded) d Bounded.self.big fun l => s.geometric (b l) l).1,
      (B.good_half S (k := fun i => -k i) (bM.trans s.bounded) (by simpa using bk.trans s.bounded) (fun i => (Test.level_realPartFourierTransform_dvd _).trans (d i)) Bounded.self.big
        fun l => by simpa only [Test.seminorm_realPartFourierTransform] using s.geometric (b' l) l).2, .of_eq_zero (by simp), .of_forall fun _ => .of_eq_zero fun i p m => ?_⟩
    rw [chain_mirror, half_fmirror _ _ _ (Window.fits_of_level (N := .sym (M i)) (d i) (d i)), half_mirror (inTube_of_both m) _ (by simpa using d i), ← Test.fmirror_eq', sub_self]
  | @hodge M _ k φ bM bk b =>
    replace bM := bM.trans s.bounded
    replace bk := bk.trans s.bounded
    replace b (l) := (b l).trans s.bounded
    obtain ⟨ψ, s, -⟩ := exists_shape n
    obtain ⟨w, bw, o, h⟩ := B.narrow S bM bk
    have p (i) := zero_lt_one.trans_le (o i)
    have bc := (bM.mul bw).pow n
    have one (i) : 1 ≤ (M i * w i) ^ n := one_le_pow₀ (one_le_mul_of_one_le_of_one_le (mod_cast NeZero.one_le) (o i))
    obtain ⟨b0, t⟩ := B.thin_hodge S (R := R) (φ := fun i => twistS (φ i)) M k (by simpa using b)
    obtain ⟨-, t'⟩ := B.thin_hodge S (R := R) (φ := fun i => (M i * w i) ^ n • stretch (w i)⁻¹ (Entry.round _ 1)) M k fun l => by
      simpa only [Schwartz.size_smul] using bc.norm.mul (bounded_stretch _ (fun i => inv_pos.2 (p i)) (.inv_of_le one_pos o) (by simpa) l)
    have c := b0.mul (.inv_of_le one_pos one)
    refine ⟨_, _, B.good_hodge S bM bk b, (B.good_avg S (k := fun i => -k i) bM (by simpa) ψ bw o).smul c, .of_eq_zero (by simp),
      .of_forall fun _ => (((t.sub (t'.smul c)).trans weak_z').sub (((h s (fun _ => le_rfl) bc).smul c).trans (weak_of_tubularBound tubular_const_z))).congr_on fun i q m => ?_⟩
    rw [s.cell_eq _ (p i), ← half_mirror (inTube_of_both m) _ (Test.level_cell_dvd _ (zero_mem _) dvd_rfl), chain_mirror, hodge_fmirror,
      show ((M i * w i) ^ n • stretch (w i)⁻¹ (Entry.round (Euc (Fin n)) 1)) 0 = (M i * w i) ^ n by simp [stretch_apply, (p i).ne', (isBump_round one_pos).zero]]
    have := (zero_lt_one.trans_le (one i)).ne'
    generalize (M i * w i) ^ n = K at *
    field_simp; ring

theorem poly_of_term {u v : Fin d → ι → P → ℝ} (he : IsExceptional R' e) (hu : ∀ a, BoundedTame R' (u a)) (hv : ∀ a, IsExact R' (v a))
    (eq : ∀ a i p, e i p ≠ 0 → u a i p = v a i p) (s : Slow R R') : (Poly (B.frame.standard 1 R) (d + 1) fun i => cls (e i) * ∏ a, cls (u a i)) ∧
      Poly (B.frame.standard 1 R) (d + 1) fun i => reflect (cls (e i) * ∏ a, cls (u a i)) := by
  obtain ⟨S, o⟩ := (he.reindex id s.bounded).exists_omega (.sym B.M)
  replace o (i p h) := tube_mono (F := B.frame) S.le_succ i (o i p h)
  obtain ⟨a, t⟩ := B.near_exceptional (S + 1) he s
  have m (a) : Mild R _ := (hu a).trans s.bounded
  simp only [map_mul, map_prod, reflect_cls]
  constructor <;> refine Poly.mono ?_ (standard_anti (Nat.le_add_left 1 S))
  · exact poly_term (U := fun i => {p | e i p ≠ 0}) a (by simp) m fun j => (B.plain_exact _ (hv j) s).nearOn.imp fun _ =>
      .imp_right fun t => (t.mono o).congr_on fun i p h => by rw [eq j i p h]
  · exact poly_term (U := fun i => {p | e i (mirror p) ≠ 0}) ((B.ample R _).near_mirror a (tubular_le_weak t) fun i p => not_imp_comm.1 (o i p)) (by simp)
      (fun j => mild_mirror (m j)) fun j => ((B.plain_exact _ (hv j) s).nearOn_mirror (B.ample R _)).imp fun _ =>
        .imp_right fun t => (t.mono fun i p => o i _).congr_on fun i p h => congrArg (· - _) (eq j i _ h)

theorem poly_of_isPoly {X : ι → Class P} (h : IsPoly d R' X) (s : Slow R R') :
    Poly (B.frame.standard 1 R) (d + 1) X ∧ Poly (B.frame.standard 1 R) (d + 1) fun i => reflect (X i) := by
  induction h with
  | term a b c e => exact B.poly_of_term a b c e s
  | add _ _ a b => simpa only [map_add] using And.intro ((a s).1.add (b s).1) ((a s).2.add (b s).2)
  | smul _ c a => simpa only [map_smul] using (a s).imp (·.smul (c.trans s.bounded)) (·.smul (c.trans s.bounded))
  | sum _ c a =>
    simpa only [map_sum] using (a (R := fun a => R a.1) fun l => (s l).imp fun _ h _ => h _).imp (poly_fibre · (c.trans s.bounded)) (poly_fibre · (c.trans s.bounded))

theorem poly_of_explicit {ξ : Class P} (h : Explicit d ξ) :
    (Poly (B.frame.standard 1 R) (d + 1) fun _ => ξ) ∧ Poly (B.frame.standard 1 R) (d + 1) fun _ => reflect ξ :=
  let ⟨_, _, a, s, e⟩ := h.exists_slow R
  (B.poly_of_isPoly a s).imp (·.near e) (·.near (by simpa using (isPullback_reflect P).negligible e))

theorem lives_of_explicit {ξ : Class P} (h : Explicit d ξ) : Lives R (B.frame.tube 1 R) fun _ => ξ := fun _ m t =>
  h.negligible_mul (.sym B.M) m (thin_zero_iff.1 (t.mono fun _ _ h => Omega_mono (pow_one _).ge h))

end Base

end Grand.HodgeSignConclusion
