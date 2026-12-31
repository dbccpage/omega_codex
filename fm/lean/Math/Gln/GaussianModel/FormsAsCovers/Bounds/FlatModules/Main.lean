import Gln.GaussianModel.FormsAsCovers.Bounds.FlatModules.ApproximateLinearity

noncomputable section
namespace FormsAsCovers.Bound.Flat.Band
open Filter Topology

variable {Λ I J : Type} [Ring Λ] (𝔹 : Band Λ) {μ ν : ∀ ⦃V⦄, Mod Λ V → ℝ} {η ε C D θ : ℝ} {V : I → Values} {U : J → Values} (m : ℕ → Λ → ℝ)

structure IsWeight : Prop where
  one : m 1 0 = 1
  generic : ∀ b ≥ 2, 𝔹.IsGeneric b fun c => m (min c b)

def Below (b : ℕ) (θ : ℝ) (w u : ℕ → Λ → ℝ) : Prop :=
  ∀ f : (ℕ → Λ → ℝ) →L[ℝ] ℝ, (∀ v, 𝔹.IsGeneric b v → f v ∈ Set.Icc 0 (v 1 0)) → f w ≤ f u + θ

structure IsBoxes (D θ : ℝ) (l : Filter I) (b : I → ℕ) (B : ∀ i, Mod Λ (V i)) (w : I → ℕ → Λ → ℝ) : Prop where
  pos : 0 < D
  nonneg : 0 ≤ θ
  box : ∀ᶠ i in l, 𝔹.IsBox (b i) (B i) (w i)
  deep : Tendsto b l atTop
  generic : ∀ g ∈ 𝔹.G, Tendsto (fun i => b i * (B i).top 𝔹.y g) l (𝓝 0)
  thick : ∀ᶠ i in l, 𝔹.Below (b i) θ ((b i : ℝ) • w i) (D • fun c => m (min c (b i)))

variable {𝔹 m} {l : Filter I} {b : I → ℕ} {B : ∀ i, Mod Λ (V i)} {w : I → ℕ → Λ → ℝ} {l' : Filter J} {b' : J → ℕ} {P : ∀ j, Mod Λ (U j)}
  {w' : J → ℕ → Λ → ℝ}

theorem Below.total {b w} (h : 𝔹.Below b θ w m) : w 1 0 ≤ m 1 0 + θ := by
  simpa [rate_apply] using h (rate (.proj 0) 1) fun v k => by simpa [rate_apply] using k.total_nonneg 1 0

theorem IsGeneric.below_smul {b} {s : ℝ} (h : 𝔹.IsGeneric b m) (le : s ≤ D) : 𝔹.Below b 0 (s • m) (D • m) := fun f k => by
  simpa using mul_le_mul_of_nonneg_right le (k m h).1

theorem HasSubbands.below {b w} {s : ℝ} (h : 𝔹.HasSubbands) (two : 2 ≤ b) (gen : 𝔹.IsGeneric b w) (ref : 𝔹.IsGeneric b m) (s0 : 0 ≤ s) (D0 : 0 ≤ D)
    (θ0 : 0 ≤ θ) (thick : ∀ e, s * w 1 e ≤ D * m 1 e + θ) : 𝔹.Below b θ (s • w) (D • m) := fun f range => by
  refine le_of_forall_pos_le_add fun δ δ0 => ?_
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt δ0 (s * w 1 0 + D * m 1 0)
  obtain ⟨e, t, mem, near⟩ := h b two f range ε ε0
  simp only [map_smul, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (le_of_abs_le (near w gen 1 le_rfl)) s0, mul_le_mul_of_nonneg_left (neg_le_of_abs_le (near m ref 1 le_rfl)) D0,
    mul_le_mul_of_nonneg_left (thick e) mem.1, mul_le_mul_of_nonneg_left mem.2 θ0]

theorem IsWeight.dominated (ref : 𝔹.IsWeight m) {b c c' : ℕ} (two : 2 ≤ b) (le : c ≤ b) (le' : c' ≤ b) {w : ℕ → Λ → ℝ}
    (thick : 𝔹.Below b θ ((b : ℝ) • w) (D • fun c => m (min c b))) {L L' : (Λ → ℝ) →L[ℝ] ℝ} {s : ℝ} (C0 : 0 < C)
    (pos : ∀ v, 𝔹.IsGeneric b v → rate L c v - rate L' c' v + s * v 1 0 ∈ Set.Icc 0 (C * v 1 0)) :
    b * (rate L c w - rate L' c' w + s * w 1 0) ≤ D * (rate L c m - rate L' c' m + s) + θ * C := by
  obtain ⟨f, eq⟩ : ∃ f : (ℕ → Λ → ℝ) →L[ℝ] ℝ, ∀ v, rate L c v - rate L' c' v + s * v 1 0 = C * f v :=
    ⟨C⁻¹ • (rate L c - rate L' c' + s • rate (.proj 0) 1), fun v => by rw [smul_apply, smul_eq_mul, mul_inv_cancel_left₀ C0.ne']; simp [rate_apply]⟩
  rw [eq, show rate L c m - rate L' c' m + s = C * f fun c => m (min c b) by simp [← eq, rate_apply, le, le', one_le_two.trans two, ref.one]]
  have k := thick f fun v k => by simpa [eq, C0] using pos v k
  simp only [map_smul, smul_eq_mul] at k
  linarith [mul_le_mul_of_nonneg_left k C0.le]

namespace IsBoxes
variable (S : 𝔹.IsBoxes m D θ l b B w) (r : 𝔹.IsFirm) (ref : 𝔹.IsWeight m) (h : IsGauge 𝔹.Z C μ) (C0 : 0 ≤ C) (η0 : 0 < η)
include S

theorem len_le (one : m 1 0 = 1) : ∀ᶠ i in l, (B i).len ≤ D + θ := by
  filter_upwards [S.box, S.thick, S.deep.eventually_ne_atTop 0] with i box le pos
  simpa [one, box.total pos, box.len_eq, Nat.one_le_iff_ne_zero.2 pos] using le.total

theorem tendsto_corank (one : m 1 0 = 1) : Tendsto (fun i => (B i).corank 𝔹.y) l (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => Mod.corank_nonneg ..) ?_ ((tendsto_const_div_atTop_nhds_zero_nat (D + θ)).comp S.deep)
  filter_upwards [S.box, S.len_le one, S.deep.eventually_gt_atTop 0] with i box le pos
  exact (le_div_iff₀' (mod_cast pos)).2 (box.len_eq ▸ le)

include r ref h C0 η0

theorem eventually_near {L : ℕ → (Λ → ℝ) →L[ℝ] ℝ} {g : ℕ → Λ} {A : ℕ → ℝ} (f : ∀ c ≥ 2, 𝔹.Fits η μ c (L c) (g c) (A c)) :
    ∀ᶠ c in atTop, ∀ᶠ i in l, |μ (B i) - b i * rate (L c) c (w i)| ≤ 14 * η * (D + θ) + θ * C ∧ ∀ ⦃K K' X⦄, (B i).Piece K K' X →
      |μ X - (L c (𝔹.share _ c (count (b i) c) K') - L c (𝔹.share _ c (count (b i) c) K))| ≤ 14 * η * (D + θ) + θ * C := by
  have falls {c} (two : 2 ≤ c) : ∀ᶠ b in atTop, (∀ v, 𝔹.IsGeneric b v → rate (L b) b v ≤ rate (L c) c v + 4 * η * v 1 0) ∧
      rate (L b) b m ≤ rate (L c) c m + 4 * η := by
    filter_upwards [eventually_ge_atTop c, (tendsto_natCast_atTop_atTop.const_mul_atTop η0).eventually_ge_atTop (A c * c * (4 * c + 3))] with b p q
    have k (v) := (f c two).falls (v := v) (by omega) h (f b (two.trans p)) (by omega) q
    exact ⟨k, by simpa [rate_apply, p, show 1 ≤ b by omega, ref.one] using k _ (ref.generic b (two.trans p))⟩
  have low {c b v} (two : 2 ≤ c) := (f c two).compare (C := 0) (b := b) (v := v) (by omega) (.zero η0) (fun _ _ l => by simpa using h.nonneg l) le_rfl
  have zero (c v) : rate (Λ := Λ) 0 c v = 0 := by simp [rate_apply]
  have bdd : BddBelow (.range fun c => rate (L (c + 2)) (c + 2) m) := ⟨-(2 * η), Set.forall_mem_range.2 fun c => by
    simpa [rate_apply, ref.one, neg_le] using low (c := c + 2) le_add_self (ref.generic (c + 2) le_add_self)⟩
  obtain ⟨c₀, best⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ c, rate (L (c + 2)) (c + 2) m) η0)
  filter_upwards [eventually_ge_atTop 2, falls (c := c₀ + 2) le_add_self] with c two fall
  have c0 : c ≠ 0 := by omega
  have F := f c two
  have small := (((S.generic _ F.mem).const_mul (6 * A c)).add ((S.tendsto_corank ref.one).const_mul (A c * c * (4 * c + 2)))).eventually_le_const
    (u := η * D) (by simpa using mul_pos η0 S.pos)
  filter_upwards [S.box, S.len_le ref.one, S.thick, S.deep.eventually_ge_atTop c, S.deep.eventually (falls two), small] with i box len thick le pos small
  have two' := two.trans le
  have b0 : b i ≠ 0 := by omega
  have tile : b i * rate (L (b i)) (b i) (w i) ≤ _ := (by rw [rate_apply]; field_simp : _ = L (b i) (w i (b i))).trans_le (box.le_gauge h (f _ two'))
  have dom := ref.dominated (C := C + 8 * η) (s := 4 * η) (L := L c) (L' := L (b i)) two' le le_rfl thick (by positivity)
    fun v k => ⟨by linarith [pos.1 v k], by
      linarith [(Fits.zero η0).compare c0 F (fun _ _ l => by simpa using h.le l) C0 k, low two' k, zero c v, zero (b i) v]⟩
  rw [box.total b0] at dom
  have inf := ciInf_le bdd (b i - 2)
  rw [Nat.sub_add_cancel two'] at inf
  have gap := mul_le_mul_of_nonneg_left (show rate (L c) c m - rate (L (b i)) (b i) m ≤ 5 * η by linarith only [inf, best, fall.2]) S.pos.le
  have y := (B i).corank_nonneg 𝔹.y
  have t := (B i).top_nonneg 𝔹.y (g c)
  have a := F.nonneg
  have e := congrArg (η * ·) box.len_eq
  have up {K K' X} (x : (B i).Piece K K' X) :
      μ X ≤ L c (𝔹.share _ c (count (b i) c) K') - L c (𝔹.share _ c (count (b i) c) K) + 2 * η * (B i).len + η * D := by
    have k : (c * count (b i) c : ℝ) ≤ 2 * b i := mod_cast count_le.trans (by omega)
    linarith only [F.le_share h c0 box.depth (le_count c0) x, mul_le_mul_of_nonneg_left k (mul_nonneg a t), small]
  have top : |L c (𝔹.share (B i) c (count (b i) c) ⊤) - b i * rate (L c) c (w i)| ≤ η * (B i).len + η * D := by
    have k := mul_le_mul_of_nonneg_left ((div_le_iff₀' (by positivity)).2 (box.abs_top F le)) (b i).cast_nonneg
    refine (abs_sub_le _ (b i * rate (L c) c (𝔹.weight (B i))) _).trans ((add_le_add (F.abs_share c0 box.depth) (Eq.trans_le ?_ k)).trans ?_)
    · simp only [rate_apply, ← mul_sub, ← sub_div, abs_mul, abs_div, Nat.abs_cast]
    · rw [box.flat]; linarith only [small, e, show 0 ≤ A c * (b i * (B i).top 𝔹.y (g c)) by positivity,
        show 0 ≤ A c * c * (4 * c + 1) * (B i).corank 𝔹.y by positivity]
  replace top := abs_le.1 top
  have p := mul_le_mul_of_nonneg_left len η0.le
  have q := mul_nonneg η0.le (B i).len_nonneg
  have r := mul_pos η0 S.pos
  have s := mul_nonneg η0.le S.nonneg
  have u := mul_nonneg S.nonneg C0
  refine ⟨?_, fun K K' X x => ?_⟩
  · have := up .self
    rw [share_bot, map_zero] at this
    rw [abs_le]; constructor <;> linarith only [this, top.1, top.2, e, p, q, r, s, u, gap, dom, tile]
  · have lo := Mod.Stable.bot.piece x.lo bot_le
    have mid := Mod.Stable.bot.piece x.hi bot_le
    have hi := x.hi.piece .top le_top
    have v := up lo
    rw [share_bot, map_zero] at v
    rw [abs_le]; constructor
    · linarith only [v, up hi, h.piece_le box.depth.lies lo mid x, h.piece_le box.depth.lies mid .self hi, top.2, e, p, q, r, s, gap, dom, tile]
    · linarith only [up x, p, r, s, u]

theorem additive (s : 𝔹.Steady η μ) : ∀ᶠ i in l, ∀ ⦃A X Q : Mod Λ (V i)⦄, X.Subquotient (B i) → A.Short X Q →
    μ A + μ Q ≤ μ X + 3 * (14 * η * (D + θ) + θ * C) := by
  choose! L g A f using fun c (two : 2 ≤ c) => r.exists_fits h s η0 two
  obtain ⟨c, near⟩ := (S.eventually_near r ref h C0 η0 f).exists
  filter_upwards [near] with i near A X Q x e
  obtain ⟨_, _, _, a, x, q⟩ := x.pieces e
  linarith [le_of_abs_le (near.2 a), le_of_abs_le (near.2 q), neg_le_of_abs_le (near.2 x)]

theorem sub_le (s : 𝔹.Steady η μ) (h' : IsGauge 𝔹.Z C ν) (s' : 𝔹.Steady η ν) (le : ∀ ⦃V⦄ ⦃W : Mod Λ V⦄, W.Lies 𝔹.Z → ν W ≤ μ W)
    (S' : 𝔹.IsBoxes m 1 0 l' b' P w') (wt : ∀ c, ∀ᶠ j in l', (b' j : ℝ) • w' j c = m c) :
    ∀ᶠ p in l ×ˢ l', ∀ ⦃X : Mod Λ (V p.1)⦄, X.Subquotient (B p.1) →
      μ X - ν X ≤ D * (μ (P p.2) - ν (P p.2)) + 9 * (14 * η * (D + θ) + θ * C) := by
  choose! L g A f using fun c (two : 2 ≤ c) => r.exists_fits h s η0 two
  choose! L' g' A' f' using fun c (two : 2 ≤ c) => r.exists_fits h' s' η0 two
  obtain ⟨c, two, n₁, n₂, n₃, n₄⟩ := ((eventually_ge_atTop 2).and <| (S.eventually_near r ref h C0 η0 f).and <|
    (S.eventually_near r ref h' C0 η0 f').and <| (S'.eventually_near r ref h C0 η0 f).and (S'.eventually_near r ref h' C0 η0 f')).exists
  have c0 : c ≠ 0 := by omega
  filter_upwards [(n₁.and <| n₂.and <| S.box.and <| S.thick.and (S.deep.eventually_ge_atTop c)).prod_mk (n₃.and (n₄.and (wt c)))]
  rintro ⟨i, j⟩ ⟨⟨n₁, n₂, box, thick, large⟩, n₃, n₄, wt⟩ X x
  dsimp only at *
  obtain ⟨K, K', x⟩ := x.piece
  have lies := box.depth.lies
  have lo := Mod.Stable.bot.piece x.lo bot_le
  have mid := Mod.Stable.bot.piece x.hi bot_le
  have hi := x.hi.piece .top le_top
  have dom := ref.dominated (C := C + 4 * η) (s := 2 * η) (L := L c) (L' := L' c) (two.trans large) large large
    thick (by positivity) fun v k => ⟨by linarith only [(f c two).compare (C := 0) c0 (f' c two) (by simpa using le) le_rfl k],
      by linarith only [(f' c two).compare c0 (f c two) (fun _ _ l => by linarith only [h.le l, h'.nonneg l]) C0 k]⟩
  rw [box.total (by omega)] at dom
  have e (L) : rate L c m = b' j * rate L c (w' j) := by simp [rate_apply, ← wt, mul_div_assoc]
  have gap := mul_le_mul_of_nonneg_left (show rate (L c) c m - rate (L' c) c m ≤ μ (P j) - ν (P j) + 28 * η by
    rw [e, e]; linarith only [neg_le_of_abs_le n₃.1, le_of_abs_le n₄.1]) S.pos.le
  linarith only [gap, dom, le_of_abs_le n₁.1, neg_le_of_abs_le n₂.1, le_of_abs_le (n₁.2 lo), le_of_abs_le (n₁.2 x), le_of_abs_le (n₁.2 hi),
    neg_le_of_abs_le (n₁.2 .self), h'.piece_le lies lo mid x, h'.piece_le lies mid .self hi, le (lies.of_zero lo.zero), le (lies.of_zero hi.zero),
    box.len_eq ▸ mul_nonneg η0.le (B i).len_nonneg, mul_pos η0 S.pos, mul_nonneg η0.le S.nonneg, mul_nonneg S.nonneg C0]

end IsBoxes

variable (S : ∀ θ > 0, ∃ D, 𝔹.IsBoxes m D θ l b B w) (r : 𝔹.IsFirm) (ref : 𝔹.IsWeight m) (h : IsGauge 𝔹.Z C μ) (C0 : 0 ≤ C)
  (s : ∀ η > 0, 𝔹.Steady η μ) (pos : 0 < ε)
include S pos

theorem exists_small (C : ℝ) : ∃ D θ, 𝔹.IsBoxes m D θ l b B w ∧ ∃ η > 0, 14 * η * (D + θ) + θ * C ≤ ε := by
  obtain ⟨θ, θ0, p⟩ := exists_pos_mul_lt (half_pos pos) C
  obtain ⟨D, S⟩ := S θ θ0
  obtain ⟨η, η0, q⟩ := exists_pos_mul_lt (half_pos pos) (14 * (D + θ))
  exact ⟨D, θ, S, η, η0, by linarith⟩

include r ref h C0 s

theorem eventually_additive : ∀ᶠ i in l, ∀ ⦃A X Q : Mod Λ (V i)⦄, X.Subquotient (B i) → A.Short X Q → μ A + μ Q ≤ μ X + ε :=
  let ⟨_, _, S, η, η0, small⟩ := exists_small S (div_pos pos three_pos) C
  (S.additive r ref h C0 η0 (s η η0)).mono fun _ k _ _ _ x e => by linarith [k x e]

theorem eventually_null (h' : IsGauge 𝔹.Z C ν) (s' : ∀ η > 0, 𝔹.Steady η ν) (le : ∀ ⦃V⦄ ⦃W : Mod Λ V⦄, W.Lies 𝔹.Z → ν W ≤ μ W)
    (S' : 𝔹.IsBoxes m 1 0 l' b' P w') (wt : ∀ c, ∀ᶠ j in l', (b' j : ℝ) • w' j c = m c) [l'.NeBot]
    (null : Tendsto (fun j => μ (P j) - ν (P j)) l' (𝓝 0)) : ∀ᶠ i in l, ∀ ⦃X : Mod Λ (V i)⦄, X.Subquotient (B i) → μ X - ν X ≤ ε := by
  have pos' : 0 < ε / 10 := by positivity
  obtain ⟨D, _, S, η, η0, small⟩ := exists_small S pos' C
  filter_upwards [(S.sub_le r ref h C0 η0 (s η η0) h' (s' η η0) le S' wt).curry] with i k X x
  obtain ⟨j, k, z⟩ := (k.and ((null.const_mul D).eventually_le_const ((mul_zero D).trans_lt pos'))).exists
  linarith [k x]

end FormsAsCovers.Bound.Flat.Band
