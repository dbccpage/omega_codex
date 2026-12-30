import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.KernelBounds

noncomputable section

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Set
open scoped ENNReal NNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {B : Base X} {c : (P → ℝ) → ℝ → B.cone} {H : P → ℝ} {T τ m ε : ℝ} {ω : ℝ → ℝ}

def IsLarge (H : P → ℝ) : Prop := ∃ c > (0 : ℝ), majorant ≤ c • H

theorem IsLarge.nonneg : IsLarge H → 0 ≤ H | ⟨_, p, l⟩ => nonneg_of_smul_nonneg_of_pos_left (le_trans (majorant_pos · |>.le) l) p

theorem IsLarge.eventually_le (h : IsLarge H) {D : P → ℝ} (cv : IsConvex D) : ∀ᶠ t : ℝ in atTop, D ≤ t • H := by
  obtain ⟨⟨M, k⟩, c, -, l⟩ := And.intro (Divisors.exists_le cv) h
  filter_upwards [eventually_ge_atTop (|M| * c)] with t le p
  have := majorant_pos p
  grw [le_abs_self (D p), k, le_abs_self M, l p]; exact (mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right le (h.nonneg p))

theorem Base.sections_subset_of_le {E E'} (l : E ≤ E') : B.secs E ⊆ B.secs E' := fun _ m => by simpa using B.mul m (B.one (sub_nonneg.2 l))

def Base.deep (B : Base X) : Filter B.cone := atTop

theorem Base.eventually_le (E₀ : B.cone) (pos : 0 < T) : ∀ᶠ E in B.deep, E₀.1 ≤ T • E.1 :=
  (eventually_ge_atTop (⟨_, B.cone.smul_mem (inv_pos.2 pos).le E₀.2⟩ : B.cone)).mono fun _ l => (inv_smul_le_iff_of_pos pos).1 l

theorem IsSlow.mono {η D D' s} (l : D ≤ D') : IsSlow X η D s → IsSlow X η D' s
  | ⟨⟨c, a, b⟩, σ, x, u, y⟩ => ⟨⟨c, a, b.mono le_rfl l⟩, σ, x, u, sections_mono₂ (by gcongr) y⟩

namespace Pairing
variable {S : Pairing X} {I : Type*} {l : Filter I} {𝓢 : I → S.Scene c} {E : I → B.cone} {Z : ℝ × ℝ → ∀ i, Submodule (𝓢 i).R (𝓢 i).N}

variable (l H E T τ m ω Z) in
structure IsFamily : Prop where
  full {a} (i) : a ∈ Icc 0 (τ, τ) → S.IsFull (Z a i)
  bounded {a} : a ∈ Icc 0 (τ, τ) → ∀ᶠ i in l, (𝓢 i).G (Z a i) ⊥ ≤ .ofReal m
  gap {a b} {θ : ℝ} : 0 ≤ a → a ≤ b → b ≤ (τ, τ) → b ≤ a + (θ, θ) → 0 < θ → ∀ᶠ i in l, (𝓢 i).G (Z b i) (Z a i) ≤ .ofReal (ω θ)
  base {a b e} (i) : a ∈ Icc 0 τ → 0 ≤ b → 0 ≤ e → b + e ≤ τ → S.times (B.secs ((T * e) • (E i).1)) (Z (a, b) i) ≤ Z (a, b + e) i
  spread {a b e} (E₀ : B.cone) : a ∈ Icc 0 τ → 0 ≤ b → 0 < e → b + e ≤ τ → ∀ᶠ i in l, S.spread E₀ (Z (a, b) i) ≤ Z (a, b + e) i
  takes {a b e D} : b ∈ Icc 0 τ → 0 ≤ a → a ≤ e → e < τ → D ≤ (e - a) • T • H → Takes l D (Z (a, b)) (Z (e, b))

namespace IsFamily
variable (h : IsFamily H T τ m ω l E Z) (z : Tendsto ω (𝓝 0) (𝓝 0))
include h z

theorem isDeep {a b} (x : a ∈ Icc 0 τ) (y : b ∈ Ico 0 τ) : IsDeep l (Z (a, b)) := by
  have mem : (a, b) ∈ Icc 0 (τ, τ) := ⟨⟨x.1, y.1⟩, x.2, y.2.le⟩
  refine ⟨fun i => h.full i mem, ⟨_, h.bounded mem⟩, fun E₀ => ENNReal.tendsto_nhds_zero.2 fun ε p => ?_⟩
  obtain ⟨θ, q, small, le⟩ := (((ENNReal.tendsto_ofReal z).eventually_le_const (ENNReal.ofReal_zero ▸ p)).and (eventually_le_nhds (sub_pos.2 y.2))).exists_gt
  have top : b + θ ≤ τ := by linarith
  filter_upwards [h.spread E₀ x y.1 q top, h.gap (b := (a, b + θ)) mem.1 (by simp [q.le]) ⟨x.2, top⟩ (by simp [q.le]) q] with i u v
  exact (Gauge.mono_left _ u).trans (v.trans small)

theorem free_le {C : S.Contacts} {D j} (free : S.IsFree) (base : C.ExchangesWithinBase B) (deep : Tendsto E l B.deep) (cv : IsConvex H) (cD : IsConvex D) (pos : 0 < T)
    (window : 0 ≤ j ∧ j + 1 ≤ τ) : ∀ᶠ ν : NNReal in atTop, ∀ᶠ i in l, (𝓢 i).G ((𝓢 i).row (D + T • j • (H + (E i).1)) (Z 0 i)) ⊥ ≤ ν := by
  obtain ⟨⟨E₀, base⟩, zj, top⟩ := And.intro (base.free (c := c)) window
  have x : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, by linarith⟩
  have convex := Divisors.add_mem cD (Divisors.smul_mem (mul_nonneg pos.le zj) cv)
  have wide := Divisors.add_mem convex X.isConvex_first
  obtain ⟨first, last⟩ := And.intro (h.isDeep z x ⟨le_rfl, by linarith⟩) (h.isDeep z x (b := j + 2⁻¹) ⟨by positivity, by linarith⟩)
  obtain ⟨⟨r, bound⟩, fin⟩ := And.intro last.bounded (free.finite (Divisors.add_mem wide X.isConvex_first))
  filter_upwards [(ENNReal.tendsto_coe_nhds_top.2 tendsto_id).eventually_const_le (u := Rk (S.gen (D + (T * j) • H + X.first + X.first)) ⊥ * r + 1) (by finiteness)] with ν large
  filter_upwards [bound, Below.iff.1 (last.below free (Divisors.add_mem wide X.isConvex_first)) 1 one_pos, first.finite free wide,
    deep.eventually (B.eventually_le E₀ (show 0 < T * 2⁻¹ by positivity))] with i bound below finite near
  rw [smul_smul, smul_add, ← add_assoc]
  exact (base _ convex _ (B.cone.smul_mem (mul_nonneg pos.le zj) (E i).2) (first.full i) (last.full i) (le_trans (biSup_mono (B.sections_subset_of_le (by rw [mul_add, add_smul]; gcongr)))
    (zero_add (j + 2⁻¹) ▸ h.base i x le_rfl (by positivity) (by linarith))) finite).trans (below.trans (le_trans (by gcongr) large))

end IsFamily

variable (c H T τ m ε ω) in
def Contacts.Bounds.{u} (C : S.Contacts) (D : P → ℝ) (J : Finset ℝ) (t₀ μ ν : ℝ) : Prop :=
  ∀ ⦃I : Type u⦄ ⦃l : Filter I⦄ ⦃𝓢 : I → S.Scene c⦄ ⦃E⦄ (A : Finset _), Tendsto E l B.deep → (∀ Z ∈ A, IsFamily (𝓢 := 𝓢) H T τ m ω l E Z) → ∃ s : I → C.State,
    (∀ i, (s i).Keeps (t₀ • X.first) (.ofReal μ) ν) ∧ ∀ Z ∈ A, ∀ j ∈ J, ∀ᶠ i in l,
      (𝓢 i).G ((𝓢 i).row (D + (T * j) • (H + (E i).1)) (Z 0 i)) ((𝓢 i).T.whole (s i).p.ker) ≤ .ofReal μ * ((𝓢 i).G (Z (j, j) i) ⊥ + .ofReal ε)

variable (c H T τ m ε ω) in
def Contacts.Joins.{u} (C : S.Contacts) (D : P → ℝ) (J : Finset ℝ) (t₀ μ ν w : ℝ) (Q : C.State → Prop := (·.Keeps (t₀ • X.first) (.ofReal μ) ν)) : Prop :=
  ∀ ⦃I : Type u⦄ ⦃l : Filter I⦄ ⦃𝓢 : I → S.Scene c⦄ ⦃E⦄ (A : Finset _), Tendsto E l B.deep → (∀ Z ∈ A, IsFamily (𝓢 := 𝓢) H T τ m ω l E Z) → ∀ G : I → Finset B.cone,
    ∃ s : I → C.State, (∀ i, Q (s i)) ∧ ∀ Z ∈ A, ∀ j ∈ J, ∀ᶠ i in l, ∀ U : B.cone → _,
      (∀ F ∈ G i, S.IsFull (U F) ∧ U F ≤ ⨆ Z ∈ A, Z 0 i ∧ S.times (B.secs (F + (T * (w / 2)) • (E i).1)) (U F) ≤ Z (0, j + w) i) →
        (𝓢 i).G ((𝓢 i).row (D + (T * j) • (H + (E i).1)) (Z 0 i) ⊔ ⨆ F ∈ G i, (𝓢 i).row (D + (T * j) • H + F) (U F)) ((𝓢 i).T.whole (s i).p.ker) ≤
          .ofReal μ * ((𝓢 i).G (Z (j, j) i) ⊥ + .ofReal ε)

theorem isFull_iSup {R N : Type} [Ring R] [AddCommGroup N] [Module R N] [Module S.Φ N] {ι : Sort*} {Z : ι → Submodule R N} (h : ∀ i, S.IsFull (Z i)) : S.IsFull (⨆ i, Z i) :=
  fun c m _ x => Submodule.iSup_induction Z (motive := (c • · ∈ ⨆ i, Z i)) x (fun i v x => Submodule.mem_iSup_of_mem i (h i c m v x)) (by simp) fun _ _ a b => by
    simpa using add_mem a b

theorem Scene.finite (𝓢 : S.Scene c) (free : S.IsFree) {D Z} (cv : IsConvex D) (full : S.IsFull Z) (fin : 𝓢.G (S.spread (c D 1) Z) ⊥ ≠ ∞) : 𝓢.G (𝓢.row D Z) ⊥ ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨free.finite cv, ENNReal.ofReal_ne_top⟩) fin)
    ((Gauge.mono_left _ ?_).trans ((𝓢.flat.slopes {(1, Z)} cv one_pos (by simpa using ⟨full, fin⟩)).trans (mul_le_mul_right (Gauge.mono_left _ ?_) _))) <;>
    simp [times, SetLike.le_def]

theorem Scene.finite_sup (𝓢 : S.Scene c) {α : Type*} {A : Finset α} {Z : α → _} {D U} (h : ∀ a ∈ A, 𝓢.G (𝓢.row D (Z a)) ⊥ ≠ ∞) (l : U ≤ ⨆ a ∈ A, Z a) :
    𝓢.G (𝓢.row D U) ⊥ ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun (a : A) _ => h a a.2) ((Gauge.mono_left _ ((𝓢.T.prod_mono le_rfl l).trans ?_)).trans
    (𝓢.G.iSup_le_sum (fun a : A => 𝓢.row D (Z a)) ⊥))
  simp only [Product.prod, Submodule.map_iSup, iSup_subtype]; exact (iSup₂_comm _).le

theorem Contacts.Freezes.exists_bottom.{u} {C : S.Contacts} (freeze : C.Freezes) (free : S.IsFree) (crude : C.EventuallyExchanges X.first 4⁻¹) (far : C.EventuallyExchanges majorant 1) :
    ∃ t₀, C.Halves t₀ ∧ ∃ μ₀ > 0, ∀ θ > 0, ∀ ζ > 0, ∃ μ ≥ μ₀, ∃ ν > 0, ∃ D, IsConvex D ∧ ∃ K ≠ ∞, ∀ ⦃c⦄ ⦃I α : Type u⦄ ⦃l : Filter I⦄ ⦃𝓢 : I → S.Scene (B := B) c⦄ (A : Finset α)
      (Z Z' : α → ∀ i, Submodule (𝓢 i).R (𝓢 i).N), (∀ a ∈ A, IsDeep l (Z a) ∧ IsDeep l (Z' a) ∧ Takes l D (Z a) (Z' a)) → ∀ ε > 0, ∃ s : C.State,
        s.Spends ζ ∧ s.Keeps (t₀ • X.first) (.ofReal μ) ν ∧ ∀ a ∈ A, s.Reaches (t₀ • X.first) l (Z a) fun i =>
          .ofReal ((1 + θ) * μ) * (𝓢 i).G (Z' a i) ⊥ + K * (𝓢 i).G (Z' a i) (Z a i) + ε := by
  refine (C.exists_keeps free crude far).imp fun t₀ ⟨halves, μ₀, p, h⟩ => ⟨halves, μ₀, p, fun θ z ζ pζ => ?_⟩
  have cv₀ := convex_first X halves.pos.le
  obtain ⟨μ, pμ, ν, pν, p, δ, slight, rank, δ', lt, keeps⟩ := h θ z ζ pζ
  obtain ⟨k, D, cv, h⟩ := freeze cv₀ slight lt rank
  refine ⟨μ, pμ, ν, pν, D, cv, _, free.finite (Divisors.add_mem cv cv), fun c I α l 𝓢 A Z Z' good ε pos => ?_⟩
  obtain ⟨η, near, z⟩ := ((A.eventually_all.2 fun a m => (good a m).2.2.bottom free (good a m).1 (good a m).2.1 cv₀ cv k pos).and eventually_mem_nhdsWithin).exists
  obtain ⟨q, u, b, odd, slight, den, mem, e, rank⟩ := h η z
  obtain ⟨s, rfl, spends, keeps⟩ := keeps q odd slight
  have eq (W) : S.image (range b) W = (S.image s.p.B W).map (S.act (S.y ↑u⁻¹)) := by
    simp only [image, e, iSup_range, Submodule.map_iSup, ← map_mul_act, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  refine ⟨s, spends, keeps, fun a m _ _ t later => ⟨t, le_rfl, fun W le => (near a m _ den b mem).mono fun i k => le_add_right (le_trans ?_ (k.trans ?_))⟩⟩
  · rw [← Gauge.map_eq _ ((𝓢 i).T.injective_act (.map S.y u⁻¹ * s.p.den)), Product.map_whole]
    refine Gauge.anti_right _ ((𝓢 i).T.prod_mono (SetLike.coe_mono ?_) le_rfl)
    grw [gen_le_all cv, eq, Units.val_mul, map_mul_act, ← le.le, ← later.2.1, s.p.map_ker]; rfl
  · dsimp only; gcongr ?_ * _ + ?_ * _ + _
    · rw [eq, map_mul_act]; exact (Rk.map_le ..).trans rank.le
    · exact Rk.mono_left (iSup₂_le (forall_mem_range.2 fun j => Submodule.map_le_iff_le_comap.2 fun _ => free.terms_gen (mem j)))

set_option maxHeartbeats 400000 in
theorem exists_slight.{u} {J : Finset ℝ} (cv : IsConvex H) (large : IsLarge H) (window : ∀ j ∈ J, 0 ≤ j ∧ j + 1 ≤ τ) (zm : 0 ≤ m) (pos : 0 < ε)
    (z : Tendsto ω (𝓝 0) (𝓝 0)) : ∃ w ∈ Ioo (0 : ℝ) 1, ∀ ⦃S : Pairing X⦄ ⦃C : S.Contacts⦄, S.IsFree → C.Freezes → C.ExchangesWithinBase B → C.EventuallyExchanges X.first 4⁻¹ →
      C.EventuallyExchanges majorant 1 → (∀ j ∈ J, C.EventuallyExchanges ((j + w) • H) w) → ∃ t₀, C.Halves t₀ ∧ ∃ μ₀ > 0, ∀ ζ > 0, ∃ μ ≥ μ₀, ∃ ν > 0, ∀ (c : _ → _ → B.cone) (e : ℝ),
        ∀ᶠ T in atTop, Contacts.Joins.{u} c H T τ m ε ω C (e • H) J t₀ μ ν w fun s => s.Keeps (t₀ • X.first) (.ofReal μ) ν ∧ C.Slight ζ s.p.B := by
  classical
  have nonneg := large.nonneg
  obtain ⟨κ, k, big⟩ := ((eventually_gt_atTop 0).and (large.eventually_le X.isConvex_first)).exists
  obtain ⟨θ, q, small, one⟩ := (((z.abs.add (tendsto_id.mul_const (m + 3))).eventually_le_const (u := ε) (by simpa)).and (eventually_lt_nhds one_pos)).exists_gt
  obtain ⟨w, pw, narrow⟩ := exists_pos_mul_lt q (2 + 7 * κ)
  refine ⟨w, ⟨pw, by nlinarith⟩, fun S C free freeze base crude all far => ?_⟩
  obtain ⟨t₀, halves, μ₀, pμ, h⟩ := Contacts.Freezes.exists_bottom.{u} (B := B) freeze free crude all
  refine ⟨t₀, halves, μ₀, pμ, fun ζ pζ => ?_⟩
  obtain ⟨μ, least, ν, pν, D, convex, K, fin, bottom⟩ := h θ q ζ pζ
  replace pμ : 0 < μ := lt_of_lt_of_le pμ least
  have unit := ENNReal.ofReal_pos.2 (mul_pos pμ q)
  obtain ⟨η, pη, tiny, thin⟩ := (((ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal z) (.inr fin)).eventually_le_const (u := .ofReal (μ * θ))
    (by simpa using mul_pos pμ q)).and (eventually_le_nhds pw)).exists_gt
  refine ⟨μ, least, ν, pν, fun c e => ?_⟩
  obtain ⟨E₀, base⟩ := base.forces (c := c) free
  filter_upwards [eventually_gt_atTop 0, (tendsto_id.atTop_mul_const pw).eventually_ge_atTop (|e| + κ), (tendsto_id.const_mul_atTop pη).eventually (large.eventually_le convex),
    J.eventually_all.2 far] with T pT seed low far I l 𝓢 E A deep family G
  have := mul_pos k pw
  have rows {Z j a} (h : Z ∈ A) (mem : j ∈ J) (x : 0 ≤ a) (y : a ≤ j + θ) : IsDeep l (Z (a, j + w)) :=
    have := window j mem; (family Z h).isDeep z ⟨x, by linarith⟩ ⟨by linarith, by linarith⟩
  obtain ⟨s₀, spends, keeps, bottom⟩ := bottom (A ×ˢ J) (fun a => a.1 (a.2 + w + 7 * (κ * w), a.2 + w)) (fun a => a.1 (a.2 + w + 7 * (κ * w) + η, a.2 + w)) (fun a mem =>
    have ⟨x, y⟩ := Finset.mem_product.1 mem; have := window _ y
    ⟨rows x y (by linarith) (by linarith), rows x y (by linarith) (by linarith),
      (family _ x).takes ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith) (by simpa [smul_smul] using low)⟩) _ unit
  have ladder (a) (mem : a ∈ A ×ˢ J) : s₀.Reaches (T • (a.2 + w) • H) l (a.1 (0, a.2 + w)) fun i =>
      letI Z := a.1 (a.2 + w + 7 * (κ * w) + η, a.2 + w) i
      .ofReal ((1 + θ) * μ) * (𝓢 i).G Z ⊥ + K * (𝓢 i).G Z (a.1 (a.2 + w + 7 * (κ * w), a.2 + w) i) + .ofReal (μ * θ) := by
    obtain ⟨x, y⟩ := Finset.mem_product.1 mem
    have := window _ y
    have big : X.first ≤ (κ / T) • T • H := by rwa [smul_smul, div_mul_cancel₀ _ pT.ne']
    obtain ⟨b, le, ge, h⟩ := halves.reaches (Z := fun b => a.1 (b, a.2 + w)) free (by positivity) big (fun _ p _ => rows x y p (by linarith))
      (fun _ _ _ p q _ => (family _ x).takes ⟨by linarith, by linarith⟩ p q (by linarith)) (bottom a mem) (t := w * T + w * T) (by positivity)
    rw [show 3 * (κ / T) * (w * T + w * T) = 6 * (κ * w) by field_simp; ring] at ge
    refine .step (add_smul (w * T) _ X.first ▸ h (by linarith)) free (far _ y) (convex_first X (by positivity)) (rows x y le_rfl (by linarith))
      (rows x y (by linarith) (by linarith)) ((family _ x).takes ⟨by linarith, by linarith⟩ le_rfl (by linarith) (by linarith) ?_)
    grw [‹X.first ≤ κ • H›]; simp only [smul_smul, ← add_smul]; gcongr ?_ • _; nlinarith
  obtain ⟨s₁, later, ladder⟩ := Contacts.forces_all (fun a m => ladder a m _ unit) le_rfl
  let F (j : J) (i) : B.cone := ⟨_, B.cone.smul_mem (mul_nonneg pT.le (window j j.2).1) (E i).2⟩
  have wide (j : J) := have := (window j j.2).1; Divisors.smul_mem (c := |e| + T * j) (by positivity) cv
  choose s last bound using fun i => Contacts.forces_all (A := J.attach) (fun j _ => base (s := s₁) (insert (F j i) (G i)) (wide j) 1 one_pos) le_rfl
  refine ⟨s, fun i => ⟨(last i).2.2 (later.2.2 keeps), C.mono (sub_le_self _ (s i).pos.le) le_rfl ((last i).1.2 ζ (later.1.2 ζ spends))⟩, fun Z inA j inJ => ?_⟩
  obtain ⟨h, zj, top⟩ := And.intro (family Z inA) (window j inJ)
  have y : j + w ∈ Icc 0 τ := ⟨by positivity, by linarith⟩
  have last : (j + w + 7 * (κ * w) + η, j + w) ≤ (τ, τ) := Prod.mk_le_mk.2 ⟨by linarith, y.2⟩
  have pτ : 0 < τ := by linarith
  filter_upwards [ladder _ le_rfl (Z, j) (Finset.mk_mem_product inA inJ), deep.eventually (B.eventually_le E₀ (mul_pos pT (half_pos pw))), deep.eventually (B.eventually_le E₀ (mul_pos pT pw)),
    h.bounded ⟨Prod.mk_le_mk.2 ⟨by positivity, y.1⟩, last⟩, A.eventually_all.2 fun Z m => ((family Z m).isDeep z ⟨le_rfl, pτ.le⟩ ⟨le_rfl, pτ⟩).finite free
      (Divisors.add_mem (wide ⟨j, inJ⟩) (convex_first X zero_le_one)),
    h.gap (a := (j, j)) ⟨zj, zj⟩ (Prod.mk_le_mk.2 ⟨by linarith, by linarith⟩) last (Prod.mk_le_mk.2 ⟨by dsimp; linarith, by dsimp; linarith⟩) q,
    h.gap (a := (j + w + 7 * (κ * w), j + w)) (Prod.mk_le_mk.2 ⟨by positivity, y.1⟩) (by simp [pη.le]) last (by simp [pη.le]) pη] with i all half near size fin gap step U good
  refine (bound i _ le_rfl ⟨j, inJ⟩ (by simp) (𝓢 i) (Z := fun D => ⨆ b : Bool, bif b then ⨆ _ : D = F ⟨j, inJ⟩ i, Z 0 i else ⨆ _ : D ∈ G i, U D)
    (h.full (a := (0, j + w)) i ⟨⟨le_rfl, y.1⟩, pτ.le, y.2⟩) fun D _ => ⟨isFull_iSup (Bool.forall_bool.2 ⟨isFull_iSup (good D · |>.1),
      isFull_iSup fun _ => h.full i ⟨le_rfl, pτ.le, pτ.le⟩⟩), ?_, ?_⟩).trans' (Gauge.mono_left _ (le_sup_of_le_right (sup_le
      (le_iSup₂_of_le _ (Finset.mem_insert_self ..) ((𝓢 i).T.prod_mono (lat_mono ?_) (le_iSup_of_le true (by simp)))) (iSup₂_le fun D m =>
      le_iSup₂_of_le D (Finset.mem_insert_of_mem m) ((𝓢 i).T.prod_mono (lat_mono ?_) (le_iSup_of_le false (by simp [m]))))))) |>.trans
    ((Gauge.mono_left _ ((𝓢 i).T.prod_mono (lat_mono ?_) le_rfl)).trans (all.trans ?_))
  · refine iSup₂_le fun a m => Submodule.map_le_iff_le_comap.2 (iSup_le (Bool.forall_bool.2 ⟨iSup_le fun o => ?_, iSup_le fun o => ?_⟩)) <;> rw [← Submodule.map_le_iff_le_comap]
    · exact iSup₂_le_iff.1 (good D o).2.2 a (B.sections_subset_of_le (by gcongr) m)
    · exact zero_add (j + w) ▸ iSup₂_le_iff.1 (h.base i ⟨le_rfl, pτ.le⟩ le_rfl y.1 (by linarith)) a (B.sections_subset_of_le (by rw [o, mul_add, add_smul]; gcongr) m)
  · exact (𝓢 i).finite_sup (A := A) (Z := fun Z => Z 0 i) fin (iSup_le (Bool.forall_bool.2 ⟨iSup_le (good D · |>.2.1), iSup_le fun _ => le_iSup₂_of_le Z inA le_rfl⟩))
  · rw [smul_add, add_smul, add_assoc]; gcongr; exact le_abs_self e
  · rw [add_smul]; gcongr; exact le_abs_self e
  · grw [one_smul, big, ← add_smul, smul_smul]; gcongr ?_ • _; dsimp at seed; linarith
  grw [step, tiny, mul_comm _ μ, ← small]
  simp (disch := positivity) only [ENNReal.ofReal_mul (p := μ), ENNReal.ofReal_add (p := 1), ENNReal.ofReal_one, mul_assoc (ENNReal.ofReal μ), ← mul_add]
  gcongr _ * ?_
  rw [one_add_mul]; nth_grw 1 [Gauge.triangle _ _ (Z (j, j) i)]; grw [gap, size]; nth_grw 1 [le_abs_self (ω θ)]
  simp (disch := positivity) only [id, ENNReal.ofReal_mul, ENNReal.ofReal_add, ENNReal.ofReal_ofNat]; exact le_of_eq (by ring)

theorem exists_joins.{u} {J : Finset ℝ} (cv : IsConvex H) (large : IsLarge H) (window : ∀ j ∈ J, 0 ≤ j ∧ j + 1 ≤ τ) (zm : 0 ≤ m) (pos : 0 < ε)
    (z : Tendsto ω (𝓝 0) (𝓝 0)) : ∃ w ∈ Ioo (0 : ℝ) 1, ∀ ⦃S : Pairing X⦄ ⦃C : S.Contacts⦄, S.IsFree → C.Freezes → C.ExchangesWithinBase B → C.EventuallyExchanges X.first 4⁻¹ →
      C.EventuallyExchanges majorant 1 → (∀ j ∈ J, C.EventuallyExchanges ((j + w) • H) w) → ∃ t₀, C.Halves t₀ ∧ ∃ μ > 0, ∃ ν > 0, ∀ (c : _ → _ → B.cone) (e : ℝ), ∀ᶠ T in atTop,
        Contacts.Joins.{u} c H T τ m ε ω C (e • H) J t₀ μ ν w := by
  refine (exists_slight.{u} (B := B) cv large window zm pos z).imp fun w ⟨p, h⟩ => ⟨p, fun S C a b c d e f => ?_⟩
  obtain ⟨t, halves, _, p, h⟩ := h a b c d e f
  obtain ⟨μ, l, ν, q, h⟩ := h 1 one_pos
  exact ⟨t, halves, μ, p.trans_le l, ν, q, fun c e => (h c e).mono fun T h _ _ _ _ A a b G => (h A a b G).imp fun _ => And.imp_left (· · |>.1)⟩

theorem exists_bounds.{u} {J : Finset ℝ} (cv : IsConvex H) (large : IsLarge H) (window : ∀ j ∈ J, 0 ≤ j ∧ j + 1 ≤ τ) (zm : 0 ≤ m) (pos : 0 < ε)
    (z : Tendsto ω (𝓝 0) (𝓝 0)) : ∃ w > (0 : ℝ), ∀ ⦃S : Pairing X⦄ ⦃C : S.Contacts⦄, S.IsFree → C.Freezes → C.ExchangesWithinBase B → C.EventuallyExchanges X.first 4⁻¹ →
      C.EventuallyExchanges majorant 1 → (∀ j ∈ J, C.EventuallyExchanges ((j + w) • H) w) → ∃ t₀, C.Halves t₀ ∧ ∃ μ > 0, ∃ ν > 0, ∀ (c : _ → _ → B.cone) (e : ℝ), ∀ᶠ T in atTop,
        Contacts.Bounds.{u} c H T τ m ε ω C (e • H) J t₀ μ ν := by
  obtain ⟨w, p, h⟩ := exists_joins.{u} (B := B) cv large window zm pos z
  refine ⟨w, p.1, fun S C a b c d e f => ?_⟩
  obtain ⟨t, halves, μ, p, ν, q, h⟩ := h a b c d e f
  exact ⟨t, halves, μ, p, ν, q, fun c e => (h c e).mono fun T h _ _ _ _ A a b => (h A a b fun _ => ∅).imp fun _ => And.imp_right fun h Z x j y =>
    (h Z x j y).mono fun _ h => (Gauge.mono_left _ le_sup_left).trans (h ⊥ (by simp))⟩

end Pairing

end FormsAsCovers.Summit.Diagonal
