import Gln.GaussianModel.FiniteCovers.Algebraicity.DivisibilityMarkings.SharpBound

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index Filter

variable {I : Index} {X : Primes}

def Pretheory.Sampled (T : Pretheory I X) (L : I.K) (x : I → ℕ) (w u τ : I.K) (θ : I.K := 1) : Prop := ∃ bad : I → Finset (Finset ℕ),
  (∀ᶠ i in I.𝒰, 3 * (bad i).card ≤ ((window (L.out i)).powersetCard (x i)).card) ∧
  ∀ D : Div I X, (∀ᶠ i in I.𝒰, D.s.set i ∈ (window (L.out i)).powersetCard (x i) \ bad i) → τ ≤ T.h1 (.dvd D.s D.good θ) w u

structure Pretheory.Steady (T : Pretheory I X) (D : Div I X) (L w u η μ ε G : I.K) (n : I.N) : Prop where
  subset : ∀ p ∈ D.s, p ∈ PrimeSet.window L
  few : D.s.IsSparsePrimeSet
  le_level : 1 - ε ≤ u
  level_le : u + η ≤ 1
  corank_le (ξ) : T.corank D.B w ξ u ≤ μ
  mul_le_sum : n.val * ((1 - ε) * μ) ≤ n.sum fun j =>
    T.reward (.window L) 1 ((1 + η) * w) (j.val * G - D.s.logCard) (T.piece D.B ((1 + η) * w) (j.val * G) (u + η))

variable {T : Theory I X} {L Λ ε τ θ : I.K}

private theorem tame_share {J : I → Type} [∀ i, Fintype (J i)] (t : ∀ i, Finset (J i)) : I.Tame fun i => (t i).card / Fintype.card (J i) :=
  (I.tame_const 1).of_le <| .of_forall fun i =>
    (abs_of_nonneg (by positivity)).trans_le (div_le_one_of_le₀ (Nat.cast_le.2 (t i).card_le_univ) (by positivity))

private theorem is_third : I.IsTameRepresentative (fun _ => 3⁻¹) 3⁻¹ := (I.is_ofNat 3).inv three_ne_zero

theorem Sampling.exists_of_is (X) {x : I → ℕ} {l} (hL : L.Large) (h : I.IsTameRepresentative (fun i => Real.log (x i)) l) (pos : 0 < l) (le : l ≤ L / 4) :
    ∃ S : Sampling I X, S.W.s = .window L ∧ S.logCard = l ∧ ∀ᶠ i in I.𝒰, S.sets i = (window (L.out i)).powersetCard (x i) := by
  let W := PrimeSet.window L
  have e : ∀ᶠ i in I.𝒰, min (max 1 (x i)) (W.set i).card = x i := by
    filter_upwards [h.eventually_pos pos, h.eventually_lt W.is_logCard (by linarith [PrimeSet.half_le_logCard hL])] with i a b
    have : 0 < x i := Nat.pos_of_ne_zero fun e => by simp [e] at a
    have := Nat.cast_lt.1 ((Real.log_lt_log_iff (Nat.cast_pos.2 this) (Nat.cast_pos.2 (W.nonempty i).card_pos)).1 b)
    omega
  exact ⟨⟨⟨W, fun _ k => PrimeSet.has_of_mem hL k X.eventually_good⟩, fun i => min (max 1 (x i)) (W.set i).card,
    fun i => lt_min (by omega) (W.nonempty i).card_pos, fun _ => min_le_right ..⟩, rfl, (h.congr (e.mono fun i e => by simp only [e])).eq,
    (e.and (PrimeSet.window_set hL)).mono fun i e => congrArg₂ _ e.1 e.2⟩

theorem Sampling.exists_steady {S : Sampling I X} (hW : S.W.s = .window L) (hL : L.Large) (few : ∀ k : ℕ, k * S.logCard ≤ I.logU)
    {χ : Div I X → I.K} {W η e B ε' : I.K} (wide : 2 * (L + 1) ≤ W) (ε₀ : 0 < ε) (ε₁ : ε ≤ 5⁻¹) (hε : 5 * ε ≤ ε') (τ₀ : 0 < τ) (η₀ : 0 < η)
    (B₁ : 1 ≤ B) (hB : (2 * (L + 1)).log - τ.log ≤ B) (hη : 9 * η * B ≤ ε ^ 2) (many : (4 / (η / 2)).log ≤ S.logCard)
    (e₀ : 0 ≤ e) (he : e * (L + 1) < ε * τ) (χ₁ : ∀ D, χ D ∈ Set.Icc 0 1)
    (near : ∀ D ∈ S.family, ∀ D' ∈ S.family, D.Near D' → χ D ≤ χ D' + e) (h : τ ≤ S.family.mean fun D => χ D * T.h1 D.B W (1 - ε))
    (G n) (hχ : Internal χ := by fun_prop) :
    ∃ D ∈ S.family, 0 < χ D ∧ ∃ w ∈ Set.Icc (W / 2) W, ∃ u μ, τ / 5 ≤ μ ∧ T.Steady D L w u η μ ε' G n := by
  have L₀ := hL.pos
  have W₀ : 0 < W := by linarith
  have hm := S.W.below_window hL fun _ k => hW ▸ k
  have B₀ : 0 < B / (ε / 2) := div_pos (by linarith) (half_pos ε₀)
  obtain ⟨J, J₀, J₁, J₂⟩ : ∃ J : I.N, 0 < J ∧ B ≤ J.val * (ε / 2) ∧ (J.val - 1) * (ε / 2) < B :=
    ⟨_, K.ceil_pos B₀, (div_le_iff₀ (half_pos ε₀)).1 (K.le_ceil _),
      (lt_div_iff₀ (half_pos ε₀)).1 (sub_lt_iff_lt_add.2 (K.ceil_lt_add_one B₀.le))⟩
  have step (j) (hj : j ≤ J) : 0 ≤ j.val * η ∧ 3 * (j.val * η) ≤ ε ∧ (1 - j.val * η) * W ∈ Set.Icc (W / 2) W := by
    have a := mul_nonneg j.val_nonneg η₀.le
    have b : j.val * ε ≤ 3 * B := by linarith [mul_le_mul_of_nonneg_right (N.val_mono hj) ε₀.le]
    have c : 3 * (j.val * η) ≤ ε := le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_right b η₀.le]) ε₀
    exact ⟨a, c, by nlinarith only [c, ε₁, W₀], by nlinarith only [a, W₀]⟩
  let f (j : I.N) := S.family.mean fun D => χ D * T.corank D.B ((1 - j.val * η) * W) 0 (1 - ε - 3 * (j.val * η))
  have lower (j) (hj : j ≤ J) : τ ≤ f j := h.trans <| S.family.mean_mono fun D hD =>
    have ⟨a, b, c, d⟩ := step j hj
    mul_le_mul_of_nonneg_left ((T.h1_anti_width (below hD (hm.mono (by linarith))) d (by linarith)).trans
      ((T.h1_anti _ _ (by linarith)).trans (T.h1_le_corank D _ 0 (by linarith)))) (χ₁ D).1
  have upper : f J ≤ 2 * (L + 1) := S.family.mean_le fun D hD => (mul_le_of_le_one_left (T.corank_nonneg ..) (χ₁ D).2).trans <| by
    have ⟨a, b, c, d⟩ := step J le_rfl
    generalize (1 - J.val * η) * W = w at c
    have : 1 / 2 ≤ 1 - ε - 3 * (J.val * η) := by linarith
    generalize 1 - ε - 3 * (J.val * η) = u at this
    linarith [T.h1_add_corank_le (w := w) (below hD hm) (by linarith) 0 u, T.h1_nonneg D.B w u,
      mul_le_mul_of_nonneg_right this (T.corank_nonneg D.B w 0 u)]
  obtain ⟨j, hj, ratio⟩ := J.exists_small_ratio f (c := 1 + ε) J₀ (by positivity) (fun j hj => τ₀.trans_le (lower j hj)) (by
    have : ε / 2 ≤ (1 + ε).log := le_trans (by field_simp; nlinarith only [ε₀, ε₁]) (K.one_sub_inv_le_log (by positivity))
    linarith [K.log_le_log τ₀ (lower 0 J₀.le), K.log_le_log (τ₀.trans_le (lower J le_rfl)) upper,
      mul_le_mul_of_nonneg_left this J.val_nonneg]) (by unfold f; fun_prop)
  have lower := lower j hj.le
  obtain ⟨a, -⟩ := step j hj.le
  obtain ⟨-, b, hw⟩ := step (j + 1) (N.add_one_le_iff.2 hj)
  obtain ⟨w, ew⟩ : ∃ w, w = (1 - (j + 1).val * η) * W := ⟨_, rfl⟩
  obtain ⟨u, eu⟩ : ∃ u, u = 1 - ε - 3 * ((j + 1).val * η) := ⟨_, rfl⟩
  replace ratio : (S.family.mean fun D => χ D * T.corank D.B w 0 u) ≤ (1 + ε) * f j := by rw [ew, eu]; exact ratio
  rw [← ew] at hw
  push_cast at ew eu b
  have ww : w ≤ (1 + η) * w := le_mul_of_one_le_left (by linarith [hw.1]) (by linarith)
  let r (D : Div I X) (ξ) := T.reward S.W.s 1 ((1 + η) * w) (ξ - S.logCard) (T.piece D.B ((1 + η) * w) ξ (u + η + η))
  let A (D) := n.range.mean fun k => r D (k.val * G)
  have hr : Internal fun z : Div I X × I.N => r z.1 (z.2.val * G) := by unfold r; fun_prop
  have hA : Internal A := hr.mean _
  have earn : (u + η + η) * f j - e * (L + 1) ≤ S.family.mean fun D => χ D * A D := by
    unfold A r
    rw [S.family.mean_congr fun D _ => (n.range.mean_const_mul (χ D)).symm, Family.mean_comm _ _]
    exact n.range.le_mean fun k _ => sub_le_iff_le_add.2 <| S.mean_corank_le T hm (by linarith [hw.1])
      (by linarith [mul_le_mul_of_nonneg_left hw.2 η₀.le]) (half_pos η₀) many (by linarith) (by linarith) e₀ (fun D => (χ₁ D).1) near _
  obtain ⟨D, hD, best⟩ := S.family.exists_mean_le fun D => χ D * A D - (1 - 5 * ε) * (χ D * T.corank D.B w 0 u) - ε * τ
  rw [Family.mean_sub _, Family.mean_sub _, Family.mean_const_mul _ _, Family.mean_const] at best
  have gain : ε * τ < χ D * (A D - (1 - 5 * ε) * T.corank D.B w 0 u) := by
    have f₀ := τ₀.trans_le lower
    linarith [mul_le_mul_of_nonneg_left ratio (show 0 ≤ 1 - 5 * ε by linarith), mul_le_mul_of_nonneg_left lower ε₀.le,
      mul_le_mul_of_nonneg_right (show 1 - 2 * ε ≤ u + η + η by linarith) f₀.le, mul_pos (mul_pos ε₀ ε₀) f₀]
  have pos := pos_of_mul_pos_right ((mul_pos ε₀ τ₀).trans gain) (χ₁ D).1
  have gain' := gain.trans_le (mul_le_of_le_one_left pos.le (χ₁ D).2)
  have rank (ξ) := T.corank_anti D.B w 0 ξ (lt_add_of_pos_right u η₀)
  have Aμ : A D ≤ T.corank D.B w 0 u := n.range.mean_le (fun k _ =>
    (T.reward_anti _ (hm.mono (by linarith [hw.1])) (T.piece_le_β ..) (T.piece_mono D.B _ ww (lt_add_of_pos_right _ η₀))).trans
      ((T.reward_le_gap _ _ _ (T.piece_le_β ..)).trans ((T.gap_piece ..).trans_le (rank _)))) (hr.comp₂ (internal_const D) internal_id)
  refine ⟨D, hD, pos_of_mul_pos_left ((mul_pos ε₀ τ₀).trans gain) pos.le, w, hw, u + η, T.corank D.B w 0 u,
    le_of_mul_le_mul_left (by linarith) ε₀, hW ▸ subset hD, D.s.few_iff_mul_logCard_le.2 (logCard_eq hD ▸ few), by linarith, by linarith, rank, ?_⟩
  rw [logCard_eq hD, ← hW]
  exact mul_le_mul_of_nonneg_left (show _ ≤ A D by linarith [mul_le_mul_of_nonneg_right hε (T.corank_nonneg D.B w 0 u)]) n.val_nonneg

theorem Sampling.exists_weight {S : Sampling I X} {m w w' u u' g H : I.K} (hm : S.W.Below m) (hw : m ≤ w) (g₀ : 0 < g)
    (many : (4 / g).log ≤ S.logCard) (hH : 1 ≤ H) (small : (S.family.mean fun D => T.h1 D.B w u) ≤ 3⁻¹ * H) (τ₀ : 0 ≤ τ)
    (most : S.family.Most 4⁻¹ fun D => τ ≤ T.h1 D.B w' u') :
    ∃ χ : Div I X → I.K, Internal χ ∧ (∀ D, χ D ∈ Set.Icc 0 1) ∧ (∀ D ∈ S.family, ∀ D' ∈ S.family, D.Near D' → χ D ≤ χ D' + g * m) ∧
      (τ / 3 ≤ S.family.mean fun D => χ D * T.h1 D.B w' u') ∧ ∀ D, 0 < χ D → T.h1 D.B w u < H := by
  have H₀ := one_pos.trans_le hH
  have e₀ := mul_pos g₀ hm.pos
  obtain ⟨f, hf⟩ : ∃ f : Div I X → I.K, f = fun D => T.h1 D.B w u / H := ⟨_, rfl⟩
  have int : Internal f := by rw [hf]; fun_prop
  have f₀ (D) : 0 ≤ f D := by rw [hf]; exact div_nonneg (T.h1_nonneg ..) H₀.le
  have f₁ : S.family.mean f ≤ 3⁻¹ := by rwa [hf, Family.mean_div _ _, div_le_iff₀ H₀]
  have mean := Family.Most.mean_le (f := fun D : Div I X => τ - τ * f D - max 0 (1 - f D) * T.h1 D.B w' u') (a := 0)
    (most.mono fun D _ k => by linarith [mul_le_mul (le_max_right 0 (1 - f D)) k τ₀ (le_max_left ..)]) τ₀
    fun D _ => by linarith [mul_nonneg τ₀ (f₀ D), mul_nonneg (le_max_left 0 (1 - f D)) (T.h1_nonneg D.B w' u')]
  rw [Family.mean_sub _, Family.mean_sub _, Family.mean_const, Family.mean_const_mul _ _] at mean
  refine ⟨fun D => max 0 (1 - f D), by fun_prop, fun D => by simpa using f₀ D, fun D hD D' hD' near => ?_,
    by linarith [mul_le_mul_of_nonneg_left f₁ τ₀], fun D k => (div_lt_one H₀).1 (by simpa [hf] using k)⟩
  have : f D' ≤ f D + g * m := by
    simp only [hf]
    refine le_trans ?_ (add_le_add le_rfl (div_le_self e₀.le hH))
    rw [← add_div]
    gcongr
    exact near.symm.h1_le T (below hD' hm) (below hD hm) hw g₀ (logCard_eq hD' ▸ many) _
  exact max_le (by positivity) (by linarith [le_max_right 0 (1 - f D')])

namespace Pretheory

theorem Primary.most (h : T.Primary L Λ ε τ θ) (hL : L.Large) (hε : ε ∈ Set.Ioc 0 10⁻¹) (pos : 0 < τ) (hθ : 0 < θ) :
    ∀ᶠ w : I.K in atTop, ∀ S : Sampling I X, S.W.s = .window L → w.log + Λ ≤ S.logCard →
      S.family.Most 4⁻¹ fun D => ε * τ ≤ T.h1 (.dvd D.s D.good θ) w (1 - 6 * ε) := by
  obtain ⟨μ, hμ, h⟩ := h
  filter_upwards [h, eventually_ge_atTop (θ * (L + 1))] with w ⟨ξ, Y, hY, rk, ht, earn⟩ hw S hW many
  have hr : Internal fun D : Div I X => T.reward D.s θ w (ξ - S.logCard) Y := internal_id.primes.primeMean (by fun_prop)
  have mean : (1 - ε) * μ ≤ S.family.mean fun D => T.reward D.s θ w (ξ - S.logCard) Y :=
    earn.trans <| hW ▸ (T.reward_anti_depth (δ := ξ - S.logCard) _ _ hY (by linarith)).trans S.mean_le
  refine (S.family.markov (f := fun D => μ - T.reward D.s θ w (ξ - S.logCard) Y) (fun D _ => sub_nonneg.2 ((T.reward_le_gap _ _ _ hY).trans rk))
    (mul_pos four_pos (mul_pos hε.1 (pos.trans_le hμ))) ?_).mono fun D hD k => ?_
  · rw [Family.mean_sub _, Family.mean_const]
    linarith
  · have := T.reward_le_h1 D.good (1 - 6 * ε) hθ.le
      (fun p k => (mul_le_mul_of_nonneg_left (D.below_window hL (hW ▸ S.subset hD) p k) hθ.le).trans hw) hY ht
    rw [S.logCard_eq hD] at this
    linarith [mul_le_mul_of_nonneg_left rk (show 0 ≤ 1 - 6 * ε by linarith [hε.2]), mul_le_mul_of_nonneg_left hμ hε.1.le]

theorem Primary.sampled (h : T.Primary L Λ ε τ θ) (hL : L.Large) (hε : ε ∈ Set.Ioc 0 10⁻¹) (pos : 0 < τ) (hθ : 0 < θ) :
    ∀ᶠ w : I.K in atTop, ∀ (x : I → ℕ) (l), I.IsTameRepresentative (fun i => Real.log (x i)) l → 0 < l → w.log + Λ ≤ l → l ≤ L / 4 →
      T.Sampled L x w (1 - 6 * ε) (ε * τ) θ := by
  filter_upwards [h.most hL hε pos hθ] with w h x l hx l₀ many few
  obtain ⟨S, hW, rfl, e⟩ := Sampling.exists_of_is X hL hx l₀ few
  obtain ⟨t, small, good⟩ := h S hW many
  let v (i) : S.family.J i ↪ Finset ℕ := .subtype _
  refine ⟨fun i => (t i).map (v i), ?_, fun D hD => ?_⟩
  · filter_upwards [e, (tame_share t).is.eventually_lt is_third (small.trans_lt (by norm_num))] with i e lt
    rw [div_lt_iff₀ (Nat.cast_pos.2 Fintype.card_pos), lt_inv_mul_iff₀ three_pos] at lt
    rw [← e, Finset.card_map]
    exact le_trans (b := Fintype.card (S.family.J i)) (mod_cast lt.le) (Fintype.card_coe _).le
  · obtain ⟨j, hj⟩ := (Index.eventually_exists (Q := fun i j => v i j = D.s.set i ∧ j ∉ t i)).1 <| (e.and hD).mono fun i ⟨e, k⟩ =>
      have k := Finset.mem_sdiff.1 k
      ⟨⟨_, e ▸ k.1⟩, rfl, fun mem => k.2 (Finset.mem_map_of_mem (v i) mem)⟩
    exact (good j (hj.mono fun _ => And.right)).trans_eq (Div.eq_of_internal
      (Div.internal_h1_dvd internal_id (internal_const w) (internal_const (1 - 6 * ε))) (hj.mono fun _ => And.left))

theorem Sampled.most {x : I → ℕ} {w u} (h : T.Sampled L x w u τ) {S : Sampling I X}
    (e : ∀ᶠ i in I.𝒰, S.sets i = (window (L.out i)).powersetCard (x i)) : S.family.Most 3⁻¹ fun D => τ ≤ T.h1 D.B w u := by
  obtain ⟨bad, small, good⟩ := h
  let v (i) : S.family.J i ↪ Finset ℕ := .subtype _
  let t (i) := (bad i).preimage (v i) (v i).injective.injOn
  refine ⟨t, (tame_share t).is.le is_third ?_, fun j hj => good _ <| (e.and hj).mono fun i k =>
    Finset.mem_sdiff.2 ⟨k.1 ▸ S.mem_sets ⟨j, rfl⟩ i, fun mem => k.2 (Finset.mem_preimage.2 mem)⟩⟩
  filter_upwards [e, small] with i e le
  have a : (t i).card ≤ (bad i).card := Finset.card_le_card_of_injOn (v i) (fun _ => Finset.mem_preimage.1) (v i).injective.injOn
  have b : Fintype.card (S.family.J i) = (S.sets i).card := Fintype.card_coe _
  rw [div_le_iff₀ (Nat.cast_pos.2 Fintype.card_pos), le_inv_mul_iff₀ three_pos, b, e]
  norm_cast
  omega

theorem Sampled.primary {x : I → ℕ} {y w Q : I.K} (h : T.Sampled L x w (1 - ε) τ) (hx : I.IsTameRepresentative (fun i => x i) y) (hL : I.logU ≤ L)
    (hQ : L + 1 ≤ Q) (hε : ε ∈ Set.Icc Q⁻¹ 100⁻¹) (hτ : Q⁻¹ ≤ τ) (hw : Q ^ 100 ≤ w) (hy : Q ^ 100 ≤ y) :
    T.Primary L (y.log - w.log + (100 / ε).log) (10 * ε) (τ / Q ^ 2) := by
  have l := I.large_logU.mono hL
  have L₀ := l.pos
  have q : Q.Large := l.mono (by linarith)
  have Q₀ := q.pos
  have ε₀ := (inv_pos.2 Q₀).trans_le hε.1
  have τ₀ := (inv_pos.2 Q₀).trans_le hτ
  have big : y.Large := (q.pow (by simp)).mono hy
  have pow (k) (h : k < 100) : 8 * Q ^ k ≤ Q ^ 100 := mod_cast q.mul_pow_le 8 h
  have few (k : ℕ) : k * y.log ≤ I.logU := abs_of_pos big.log.pos ▸ y.mul_log_le_logU k
  obtain ⟨S, hW, card, e⟩ := Sampling.exists_of_is X l (hx.log big.pos) big.log.pos (by have := few 4; push_cast at this; linarith)
  have mean := Family.Most.mean_le (f := fun D : Div I X => -T.h1 D.B w (1 - ε)) ((h.most e).mono fun _ _ => neg_le_neg) τ₀.le
    fun D _ => by linarith [T.h1_nonneg D.B w (1 - ε)]
  rw [Family.mean_neg _] at mean
  obtain ⟨D, hD, -, v, hv, u, μ, hμ, k⟩ := S.exists_steady (T := T) (χ := fun _ => 1) (W := w) (τ := τ / 2) (η := (Q ^ 5)⁻¹) (B := 4 * Q)
    (ε' := 10 * ε) hW l (card ▸ few) (by linarith [pow 1 (by simp)]) ε₀ (by linarith [hε.2]) (by linarith) (half_pos τ₀) (by positivity)
    (by linarith) (by
      have a := K.log_le_sub_one (inv_pos.2 (half_pos τ₀))
      rw [K.log_inv, inv_div, div_eq_mul_inv 2] at a
      linarith [K.log_le_sub_one (a := 2 * (L + 1)) (by positivity), inv_le_of_inv_le₀ Q₀ hτ])
    (le_trans (by field_simp; linarith [((q.pow two_ne_zero).ofNat_le 36 : 36 ≤ Q ^ 2)]) (pow_le_pow_left₀ (inv_pos.2 Q₀).le hε.1 2))
    (le_of_le_of_eq (K.log_le_log (by positivity) (by field_simp; linarith [pow 5 (by simp)])) card.symm) le_rfl
    (by rw [zero_mul]; positivity) (by simp) (by simp) (by simp only [one_mul]; linarith) 0 1
  have v₀ : 0 < v := by linarith [hv.1, pow_pos Q₀ 100]
  have earn := k.mul_le_sum
  simp only [mul_zero, N.sum_const, N.val_one, one_mul, S.logCard_eq hD, card] at earn
  refine (T.primary_of_leg (D.within_window l k.subset hQ) (by linarith [pow 10 (by simp), hv.1])
    ((inv_anti₀ two_pos (q.ofNat_le 2)).trans (by linarith [k.le_level, hε.2])) hL one_pos (by linarith [pow 1 (by simp), hv.1]) ?_
    (lt_add_of_pos_right _ (by positivity)) (k.corank_le 0) (by positivity) earn
    (by have := few 4; push_cast at this; linarith)).mono ?_ le_rfl ?_
  · have : Q ≤ (Q ^ 5)⁻¹ * v := (le_inv_mul_iff₀ (by positivity)).2 (by linarith [pow 6 (by simp), hv.1])
    linarith
  · have w₀ := v₀.trans_le hv.2
    have := K.log_le_log (a := w * (4 / (10 * ε))) (b := v * (100 / ε)) (by positivity) (by field_simp; linarith [hv.1])
    rw [K.log_mul w₀ (by positivity), K.log_mul v₀ (by positivity)] at this
    linarith
  · linarith [div_le_div_of_nonneg_left τ₀.le (by norm_num) ((q.pow two_ne_zero).ofNat_le 10 : 10 ≤ Q ^ 2)]

theorem Primary.exists_steady {R : I.K} (h : T.Primary L Λ ε τ) (hL : I.logU ≤ L) (hε : ε ∈ Set.Icc R⁻¹ 1000⁻¹) (pos : 0 < τ)
    (hτ : -R ≤ τ.log) (hR : L.log ≤ R) (hΛ : |Λ| ≤ R) (tame : ∀ k : ℕ, k * |Λ| ≤ I.logU) (G W : I.K) {n : I.N} (_ : 0 < n) :
    ∃ D w u μ, T.Steady D L w u (R⁻¹ ^ 5) μ (50 * ε) G n ∧ W ≤ w ∧ τ / R ^ 3 ≤ μ ∧
      D.s.logCard ∈ Set.Icc (w.log + Λ) (w.log + Λ + 2) ∧ T.h1 D.B (w / 8) L⁻¹ ≤ R ^ 5 := by
  have l := I.large_logU.mono hL
  have L₀ := l.pos
  have r := l.log.mono hR
  have R₀ := r.pos
  have R₁ : 1000000 ≤ R := r.ofNat_le 1000000
  have ε₀ := (inv_pos.2 R₀).trans_le hε.1
  obtain ⟨g, g₀, g₁, g₂⟩ : ∃ g > 0, g ≤ R⁻¹ ^ 5 / 2 ∧ g * (L + 1) ^ 2 ≤ ε * (ε * τ) :=
    ⟨min (R⁻¹ ^ 5 / 2) (ε * (ε * τ) / (L + 1) ^ 2), by positivity, min_le_left .., (le_div_iff₀ (by positivity)).1 (min_le_right ..)⟩
  obtain ⟨c, c₀, rfl⟩ : ∃ c > 0, K.log c = Λ := ⟨_, K.exp_pos tame, K.log_exp tame⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z ∈ Set.Ici ((L ^ 2) ^ 1000) := ⟨_, le_rfl⟩
  obtain ⟨V, most, big⟩ := ((h.most l ⟨ε₀, by linarith [hε.2]⟩ pos one_pos).and
    (eventually_ge_atTop (2 * W ⊔ 16 * Z ⊔ 16 * (L + 1) ⊔ 4 / g / c ⊔ 2 / c ⊔ c⁻¹ / c))).exists
  simp only [max_le_iff, div_le_iff₀ c₀, and_assoc] at big
  obtain ⟨VW, VZ, VL, Vg, V₂, Vc⟩ := big
  have V₀ : 0 < V := by linarith
  obtain ⟨x, x₁, x₂⟩ : ∃ x : I.N, V * c ≤ x.val ∧ x.val < V * c + 1 := ⟨_, K.le_ceil _, K.ceil_lt_add_one (by positivity)⟩
  have x₀ : 0 < x.val.log := K.log_pos (by linarith)
  have few (k : ℕ) : k * x.val.log ≤ I.logU := abs_of_pos x₀ ▸ x.val.mul_log_le_logU k
  obtain ⟨S, hW, card, -⟩ := Sampling.exists_of_is X l (x.is_out.log (by linarith)) x₀ (by have := few 4; push_cast at this; linarith)
  have lo := K.log_le_log (by positivity) x₁
  have hi := K.log_le_log (a := x.val) (b := 2 * (V * c)) (by linarith) (by linarith)
  have root := K.log_le_log (by positivity) Vc
  simp only [K.log_mul two_pos (mul_pos V₀ c₀), K.log_mul V₀ c₀, K.log_inv] at lo hi root
  have two := K.log_le_sub_one (I := I) two_pos
  have many : (4 / g).log ≤ S.logCard := card ▸ K.log_le_log (by positivity) (Vg.trans x₁)
  have log₁₆ := K.log_div (b := 16) V₀ (by norm_num)
  have bound := S.mean_h1_le T (w := V / 16) (G := 2002 * R) hW hL (card ▸ few) (le_trans hZ (by linarith))
    (by linarith [K.log_nonneg (I := I) (a := 16) (by norm_num)]) (by linarith)
    (by linarith [K.log_le_sub_one (I := I) (a := 16) (by norm_num), le_abs_self c.log])
  have ετ := mul_pos ε₀ pos
  have hm := S.W.below_window l fun _ k => hW ▸ k
  obtain ⟨χ, hχ, χ₁, near, mean, small⟩ := S.exists_weight (w := V / 16) hm (by linarith) g₀ many (r.pow three_ne_zero).one_le
    (bound.trans (by linarith only [mul_le_mul_of_nonneg_left hR R₀.le, mul_le_mul_of_nonneg_left R₁ (sq_nonneg R), sq_nonneg R]))
    ετ.le (most S hW (card ▸ lo))
  clear bound Vg Vc V₂ VZ x₁ x₂ log₁₆ root
  obtain ⟨D, hD, weight, w, hw, u, μ, hμ, k⟩ := S.exists_steady (T := T) (χ := χ) (W := V) (τ := ε * τ / 3)
    (η := R⁻¹ ^ 5) (B := 4 * R) (ε := 6 * ε) (ε' := 50 * ε) (e := g * (L + 1)) hW l (card ▸ few) (by linarith) (by positivity)
    (by linarith [hε.2]) (by linarith) (by positivity) (by positivity) (by linarith) (by
      have a := K.log_le_log (a := 2 * (L + 1)) (b := 4 * L) (by positivity) (by linarith [l.one_le])
      rw [K.log_mul four_pos L₀] at a
      rw [K.log_div ετ three_pos, K.log_mul ε₀ pos]
      linarith [K.log_le_sub_one (I := I) four_pos, K.log_le_sub_one (I := I) three_pos, K.log_le_sub_one R₀, R.log_inv,
        K.log_le_log (inv_pos.2 R₀) hε.1])
    (le_trans (b := (6 * R⁻¹) ^ 2) (by field_simp; linarith [(r.pow two_ne_zero).one_le]) (by gcongr; exact hε.1))
    (le_trans (by gcongr) many) (by positivity) (by linarith [mul_pos ε₀ ετ]) χ₁ near mean G n
  have w₁ := K.log_le_log (half_pos V₀) hw.1
  have w₂ := K.log_le_log ((half_pos V₀).trans_le hw.1) hw.2
  rw [K.log_div V₀ two_pos] at w₁
  have e := S.logCard_eq hD
  refine ⟨D, w, u, μ, k, by linarith [hw.1], le_trans ?_ hμ, ⟨by linarith, by linarith⟩, ?_⟩
  · exact le_trans (b := R⁻¹ * τ / 3 / 5) (by field_simp; nlinarith only [R₁]) (by gcongr; exact hε.1)
  · exact (T.h1_anti_width (w := V / 16) ((S.below hD hm).mono (by linarith)) (by linarith [hw.1]) (by positivity)).trans
      ((small D weight).le.trans (pow_le_pow_right₀ r.one_le (by simp)))

end Pretheory
end FiniteCoverTheory.DivisibilityMarkings
