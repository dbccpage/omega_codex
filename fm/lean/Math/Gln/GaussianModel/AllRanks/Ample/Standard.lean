import Gln.GaussianModel.AllRanks.Ample.Tame
noncomputable section
namespace Grand.Ample.Inner
open Limit Entry Tube Real MeasureTheory
open scoped SchwartzMap
variable {n : ℕ} {ι P : Type} [Places n P] {R r b c η s m W w : ι → ℝ} {N N' : ι → Window} {N₀ : Window} {u v : ι → P → ℝ → ℝ} {T : ι → P → ℝ → Prop}

variable (R N₀ T) in
def ThinOn (u : ι → P → ℝ → ℝ) : Prop :=
  ∃ b η : ι → ℝ, Bounded R b ∧ Negligible R η ∧ ∀ i, 0 ≤ b i ∧ ∀ p t, T i p t → |u i p t| ≤ tube N₀ (b i) (chain p) + η i * majorant p

namespace ThinOn
theorem mono (h : ThinOn R N₀ T u) (l : ∀ i p t, T i p t → |v i p t| ≤ |u i p t|) : ThinOn R N₀ T v :=
  let ⟨b, η, hb, hη, h⟩ := h; ⟨b, η, hb, hη, fun i => ⟨(h i).1, fun p t k => (l i p t k).trans ((h i).2 p t k)⟩⟩

theorem le (h : ThinOn R N₀ T u) (l : ∀ i p t, T i p t → |v i p t| ≤ u i p t) : ThinOn R N₀ T v := h.mono fun i p t k => (l i p t k).trans (le_abs_self _)

theorem congr (h : ThinOn R N₀ T u) (l : ∀ i p t, T i p t → u i p t = v i p t) : ThinOn R N₀ T v := h.mono fun i p t k => by rw [l i p t k]

theorem add (h : ThinOn R N₀ T u) (h' : ThinOn R N₀ T v) : ThinOn R N₀ T fun i p t => u i p t + v i p t := by
  obtain ⟨b, η, hb, hη, h⟩ := h
  obtain ⟨b', η', hb', hη', h'⟩ := h'
  refine ⟨_, _, (Bounded.const 2).mul (hb.add hb'), hη.add hη', fun i => ⟨by linarith [(h i).1, (h' i).1], fun p t k => ?_⟩⟩
  grw [abs_add_le, (h i).2 p t k, (h' i).2 p t k, ← mul_tube_le (add_nonneg (h i).1 (h' i).1) one_le_two le_rfl,
    tube_mono (h i).1 (le_add_of_nonneg_right (h' i).1), tube_mono (h' i).1 (le_add_of_nonneg_left (h i).1)]
  linarith

theorem smul (h : ThinOn R N₀ T u) (hc : Bounded R c) : ThinOn R N₀ T fun i p t => c i * u i p t := by
  obtain ⟨b, η, hb, hη, h⟩ := h
  refine ⟨_, _, hc.big.mul hb, hc.big.mul_negligible hη, fun i => ⟨mul_nonneg (big_pos _).le (h i).1, fun p t k => ?_⟩⟩
  have := big_pos (c i)
  grw [abs_mul, abs_le_big (c i), (h i).2 p t k, ← mul_tube_le (h i).1 (one_le_big (c i)) le_rfl]; linarith

theorem sub (h : ThinOn R N₀ T u) (h' : ThinOn R N₀ T v) : ThinOn R N₀ T fun i p t => u i p t - v i p t :=
  (h.add (h'.smul (.const (-1)))).congr fun _ _ _ _ => by ring

theorem tube (hb : Bounded R b) (b0 : ∀ i, 0 ≤ b i) : ThinOn R N₀ T fun i p _ => tube N₀ (b i) (chain p) :=
  ⟨b, _, hb, .zero, fun i => ⟨b0 i, fun _ _ _ => by simp [abs_of_nonneg (tube_nonneg (b0 i))]⟩⟩

theorem small (h : Negligible R η) : ThinOn R N₀ T fun i p _ => η i * majorant p :=
  ⟨_, _, .const 0, h.abs, fun i => ⟨le_rfl, fun p _ _ => by simp [Inner.tube, abs_of_pos (majorant_pos p)]⟩⟩

theorem z : ThinOn R N₀ T fun _ p _ => z p := (tube (.const 1) fun _ => zero_le_one).le fun _ p _ _ => by
  simp [Inner.tube, abs_of_nonneg (chain p).z_nonneg, stay_nonneg]

theorem thinAt (h : ThinOn R N₀ (fun i p t => t ∈ (chain p).times (N i).mod ∧ Central (r i) ((chain p).ball (N i) t)) u) : ThinAt R N₀ N r u :=
  let ⟨b, η, hb, hη, h⟩ := h; ⟨b, η, hb, hη, fun i p t m c => (h i).2 p t ⟨m, c⟩⟩
end ThinOn

theorem ord_tube (hb : Bounded R b) : Ord R (fun _ => majorant) fun i (p : P) => tube N₀ (b i) (chain p) := by
  obtain ⟨C, E⟩ := (estimates P).exists
  obtain ⟨M, hM, M1, k⟩ := (((AuxOrderCondition.le (.const 2)).and (.le (.const (N₀.size : ℝ)))).and ((AuxOrderCondition.le ((Bounded.const 2).mul (hb.pow 2))).and (.le ((Bounded.const (n + N₀.den : ℝ)).mul hb)))).out
  refine (ord_z.add (.of_le (fun _ => h_nonneg) (b := fun i => M i ^ C + 2 * M i ^ (C + 1)) (by fun_prop) fun i p => ?_)).smul hb
  have := M1 i
  have := h_nonneg p
  rw [abs_of_nonneg (stay_nonneg ..), stay_eq]
  refine (measureReal_mono (s₂ := Set.Icc (-(2 * M i ^ (C + 1) * majorant p)) (M i ^ C * majorant p)) (fun t h => ⟨le_of_not_gt fun l =>
    not_early (chain p).dim_ne_zero h.2 ((early_ball (E p) (k i).1.1 (k i).1.2 h.1 l).mono (by nlinarith [(k i).2.1])),
    (E p).moderate_le (k i).1.1 (k i).1.2 h.1 (central_of_height h.2 (k i).2.2).moderate⟩) (by simp)).trans ?_
  rw [volume_real_Icc]; exact max_le (by linarith) (by positivity)

theorem ord_anomaly {d : ι → ℕ} (h : Bounded R fun i => (d i : ℝ)) (ne : ∀ i, d i ≠ 0) : Ord R (fun _ => majorant) fun i (p : P) => (chain p).anomaly (d i) := by
  obtain ⟨f, e⟩ : ∃ f, Chain.origin n = average f 1 1 := ⟨(Chain.origin n).slice 0, Test.ext fun x => by
    have h := (Chain.origin n).hasLevel
    rw [Chain.level_origin] at h
    rw [average_apply _ one_pos one_ne_zero]; split_ifs with k
    exacts [h.periodic (by simp) (by simpa using k), of_not_not fun e => k (h.support e)]⟩
  have one (i) : (1 : ℝ) ≤ d i := Nat.one_le_cast_iff_ne_zero.2 (ne i)
  refine .of_le (fun _ => h_nonneg) (b := fun i => d i ^ order P * ((2 * (1 + d i)) ^ order P * Schwartz.size (order P) f)) (by fun_prop) fun i p =>
    (abs_G_le _ p).trans (mul_le_mul_of_nonneg_right ?_ (h_nonneg p))
  have := one i
  have := Schwartz.size_nonneg (order P) f
  rw [e, shrink_average f one_pos one_ne_zero (ne i), one_mul, one_div]
  refine Test.gauge_le (Test.level_cell_inv_dvd _ (zero_mem _) dvd_rfl) (ne i) ((Test.seminorm_cell_le ..).trans
    ((size_stretch_le (f := f) (a := 0) (w := (d i : ℝ)⁻¹) (by positivity) (fun _ => by rw [stretch_apply (by positivity), sub_zero]) _).trans ?_))
  rw [inv_inv, norm_zero]; gcongr; linarith [inv_le_one_of_one_le₀ (one i)]

theorem Ord.boundedSize {u : ι → P → ℝ} (h : Ord R (fun _ => majorant) u) : BoundedSize R u := let ⟨b, hb, _, h⟩ := h.out; ⟨b, hb, h⟩

variable {ψ : 𝓢(Euc (Fin n), ℝ)} {y Ψ : ι → P → ℝ}

theorem Averages.exists_unit (av : Averages R N ψ m y Ψ) (h : Cutoff R N m W w y) (base : ∀ i, N₀.mod ∣ (N i).mod) (hs : Bounded R s)
    (den : ∀ i, (N i).den ≤ s i) (size : ∀ i, N₀.size ≤ s i) (large : ∀ i, (s i ^ 5) ^ 2 ≤ m i) (mid : ∀ i p t, T i p t → Mid (s i) (chain p) N₀ t)
    (thin : ThinOn R N₀ T fun i p t => y i p - (chain p).modulusChangeTime N₀.mod (N i).mod t) (hb : Bounded R b) (hc : Bounded R c) :
    ∃ (U : ι → P → ℝ) (ρ : ι → ℝ), (∀ i, U i ∈ units P) ∧ Ord R (fun _ => majorant) U ∧ Bounded R ρ ∧ (∀ i, s i ≤ ρ i) ∧ ThinOn R N₀ T fun i p t =>
      b i * y i p + c i * Ψ i p + U i p - (b i - c i * ψ 0) * t - c i * (chain p).before N₀.mod t (average ψ (ρ i) N₀.den) := by
  obtain ⟨κ, a, η, hκ, ha, hη, near⟩ := av.near
  have s1 (i) := (one_le_den _).trans (den i)
  have κl (i) : s i ^ 2 ≤ κ i := (pow_le_pow_left₀ (by linarith [s1 i]) (le_self_pow₀ (s1 i) (by simp)) 2).trans ((large i).trans (near i).1)
  have κ1 (i) := (one_le_pow₀ (s1 i)).trans (κl i)
  have hD := hs.of_nonneg (fun _ => Nat.cast_nonneg _) den
  have ρl (i) : s i ≤ κ i * (N i).den / N₀.den := (le_div_iff₀ (by linarith [one_le_den N₀])).2 (by
    have := s1 i; have := κ1 i; grw [den_le_size N₀, size i, ← one_le_den, ← κl i]; linarith)
  have hρ := (hκ.mul hD).div_const N₀.den
  obtain ⟨v, hv, v1, V⟩ := ((AuxOrderCondition.le (hs.pow 5)).and ((AuxOrderCondition.le hs).and (.le h.bounded))).out
  have sz (i) := (h.size i).trans (V i).2.2
  have sz₀ (i) := (size i).trans (V i).2.1
  have mid' {i p t} (k : T i p t) := (mid i p t k).mid_pow_modulusChangeTime (den i)
  have tb (C : ℕ) := ThinOn.tube (N₀ := N₀) (T := T) (hv.pow C) fun i => pow_nonneg (by linarith [v1 i]) _
  choose d e using fun i => exists_eq_mul_left_of_dvd (base i)
  have dl (i) : (d i : ℝ) ≤ v i := ((Nat.cast_le.2 (Nat.le_of_dvd (NeZero.pos (N i).mod) ⟨_, e i⟩)).trans (mod_le_size _)).trans (sz i)
  obtain ⟨C, H⟩ := exists_sub_le n
  have t1 := (tb (5 * C)).le (v := fun i p t => (chain p).modulusChangeTime N₀.mod (N i).mod t + (chain p).anomaly (d i) - t) fun i p t k => by
    have a := (Mid.scale (e i) (dl i) ((den_le_size _).trans (sz₀ i)) ((den_le_size _).trans (sz i))).1 ((mid' k).mono (V i).1)
    have b := (mid i p t k).mono ((V i).2.1.trans (le_self_pow₀ (n := 5) (v1 i) (by simp)))
    rw [pow_mul]; exact abs_sub_le_iff.2 ⟨H b a, H a b⟩
  have t2 := (((thin.add .z).smul ha).add (.small hη)).le fun i p t k => (near i).2.2 p _ (mid' k).mem (moderate_mono (mid' k).moderate (by have := s1 i; positivity) (large i))
  obtain ⟨l, C, H⟩ := exists_shrink_le n
  have t3 := ((tb C).smul (bounded_average ψ hκ κ1 (fun i => (N i).den) l)).le fun i p t k =>
    H (base i) (sz i) (sz₀ i) ((mid' k).mono (V i).1) (NeZero.ne N₀.den) ((den_le_size _).trans (sz₀ i)) (fits_average ψ (one_pos.trans_le (κ1 i)) _)
  have t4 := ((tb C).smul (bounded_average ψ hρ (fun i => (s1 i).trans (ρl i)) (fun _ => N₀.den) l)).le fun i p t k =>
    H dvd_rfl (sz₀ i) (sz₀ i) ((mid i p t k).mono (V i).2.1) (NeZero.ne (N i).den) ((den_le_size _).trans (sz i)) (fits_average ψ (one_pos.trans_le ((s1 i).trans (ρl i))) _)
  refine ⟨fun i p => (b i - c i * ψ 0) * (chain p).anomaly (d i) + c i * ψ 0 * ((chain p).anomaly N₀.den - (chain p).anomaly (N i).den), _,
    fun i => add_mem (Submodule.smul_mem _ _ (anomaly_mem_units _)) (Submodule.smul_mem _ _ (sub_mem (anomaly_mem_units _) (anomaly_mem_units _))),
    ((ord_anomaly (hv.of_nonneg (by simp) dl) fun i => left_ne_zero_of_mul (e i ▸ NeZero.ne (N i).mod)).smul (by fun_prop)).add
      (((ord_anomaly (.const _) fun _ => NeZero.ne N₀.den).sub (ord_anomaly hD fun _ => NeZero.ne _)).smul (by fun_prop)), hρ, ρl,
    (((thin.smul hb).add (t1.smul (hb.sub (hc.mul (.const (ψ 0)))))).add (((t2.sub t3).add t4).smul hc)).congr fun i p t k => ?_⟩
  have κ0 := one_pos.trans_le (κ1 i)
  have ρ0 := one_pos.trans_le ((s1 i).trans (ρl i))
  simp only [average_zero ψ κ0 (NeZero.ne (N i).den), average_zero ψ ρ0 (NeZero.ne N₀.den), shrink_average ψ κ0 (NeZero.ne (N i).den) (NeZero.ne N₀.den),
    shrink_average ψ ρ0 (NeZero.ne N₀.den) (NeZero.ne (N i).den), Chain.before_timeChange _ _ _ (mid i p t k).mem]
  rw [div_right_comm (κ i * _), mul_div_cancel_right₀ _ (NeZero.ne _), mul_comm N₀.den]; ring

theorem isAmple {χ : ∀ i, AtomicBall n (N i) → ℝ} (hχ : Basic R N χ) (N₀) (ψ0 : ∀ u, 0 ≤ ψ u) (ψ1 : 0 < ψ 0) (hr : Bounded R r) {F : ∀ i, (N i).Cell n → Profile n}
    (hF : SmoothCells R F) (hc : Bounded R c) (decay : ∀ k K : ℕ, ∃ M, ∀ i a, Decay k (c i) (M / big (R i) ^ K) (F i a)) (hb : Bounded R b) {I : ι → P → ℝ → ℝ}
    (hI : ∀ i p, ∀ t ∈ (chain p).times (N i).mod, Central (r i) ((chain p).ball (N i) t) → ∀ T,
      HasTotal ((Set.Iic t).indicator fun t => thetaOf (F i) ((chain p).ball (N i) t)) (F i 0 0 0 0) T → |T - I i p t| ≤ b i * z p) :
    IsAmple R N₀ ψ r χ I fun i p => (chain p).total (N i) fun B => χ i B * thetaOf (F i) B := by
  obtain ⟨C, E⟩ := (estimates P).exists
  obtain ⟨η, hη, η0, decay⟩ := exists_negligible (Q := fun i η => ∀ a, Decay (n + 2 * C + 4) (c i) η (F i a)) (fun _ _ _ l h a => (h a).mono l) (decay _)
  obtain ⟨ε, ε₀, a, T, h₀, ha, le⟩ := exists_tolerance n hη.bounded fun i => (η0 i).le
  have hε := (hη.add h₀).of_nonneg (fun i => (T.pos i).le) fun i => (le i).1
  obtain ⟨s, hs, s1, sl⟩ := (((AuxOrderCondition.le (.const 2)).and (.le hr)).and ((AuxOrderCondition.le hχ.size).and (.le (.const (N₀.size : ℝ))))).out
  have s5 (i) := le_pow (sl i).1.1 5
  have hs' := (hs.pow 5).pow 5
  obtain ⟨N', m, W, w, ℓ, y, Ψ, fine, base, h, av, hl, large, K⟩ := exists_core T E hχ N₀ ψ0 ψ1 ((hs'.pow 2).max ((Bounded.const 2).mul ((hs'.pow (reach n)).pow 2)))
    hF hc ha fun i a => (decay i a).mono (le i).2
  simp only [max_le_iff] at large
  have den (i) : (N' i).den ≤ s i := (fine i).den ▸ (den_le_size _).trans (sl i).2.1
  obtain ⟨v, hv, v1, vl⟩ := (((AuxOrderCondition.le h.bounded).and (.le hs)).and (.le (((hs.of_nonneg (by simp) den).pow 2).mul ((Bounded.const 2).mul hl)))).out
  obtain ⟨D, H⟩ := exists_sub_le_base n
  have εh (i) (p : P) := mul_pos (T.pos i) (majorant_pos p)
  have v0 (i) : 0 ≤ (v i ^ 5) ^ D := by have := v1 i; positivity
  have g0 (i) (p : P) : 0 < tube N₀ ((v i ^ 5) ^ D) (chain p) + ε i * majorant p := add_pos_of_nonneg_of_pos (tube_nonneg (v0 i)) (εh i p)
  have hg := (ord_tube (P := P) (N₀ := N₀) ((hv.pow 5).pow D)).add ((Ord.refl fun _ => h_nonneg).smul hε.bounded)
  let S := T.thinStandardScales (fun i p => (g0 i p).le) hg y Ψ
  have thin {T u} (k : S.Thin u) : ThinOn R N₀ T fun i p _ => u i p :=
    let ⟨M, hM, _, k⟩ := k.out; (((ThinOn.z.add ((ThinOn.tube ((hv.pow 5).pow D) v0).add (.small hε))).add (.small hε)).smul hM).le fun i p _ _ => k i p
  obtain ⟨record, K⟩ := K _ (fun i p => (g0 i p).le) hg
  obtain ⟨V, hV, V0, wide⟩ := record.exists_window h (T.fibre ..) hs' hl (fun i => (large i).2.2) (fun i => (large i).2.1.2)
    ((Ord.refl S.e_nonneg).le fun i p => (abs_of_pos (g0 i p)).trans_le (by dsimp only [S]; linarith [εh i p, (chain p).z_nonneg])) g0 fun i p k => by
    have two := (h.two i).trans (vl i).1.1
    have mid {t} (l : t < y i p) (k) := Mid.of_moderate two ((den i).trans (vl i).1.2) (h.mem l) (moderate_mono (h.moderate l) (by linarith [h.two i]) (vl i).1.1) (.inl k)
    have l := sub_lt_self (y i p) (half_pos (εh i p))
    linarith [εh i p, H (base i) (((h.size i).trans (vl i).1.1).trans (le_pow two 5)) (((sl i).2.2.trans (vl i).1.2).trans (le_pow two 5))
      (mid (sub_lt_self _ (g0 i p)) (k.mono (vl i).2)) (mid l ((precedes (h.mem l) (by linarith [εh i p, tube_nonneg (N := N₀) (c := chain p) (v0 i)])).spans (k.mono (vl i).2)))]
  obtain ⟨u, M, hu, ou, hM, J⟩ := K _ (hV.add (.of_small (.refl S.εh_nonneg))) fun i p => add_pos_of_nonneg_of_pos (V0 i p) (εh i p)
  obtain ⟨H, u', dom, oH, ou', near, α, β, hα, hβ, std⟩ := T.exists_dominated hu h.ord av.ord ou
  have win {i p t} (k : Mid ((s i ^ 5) ^ 5) (chain p) (N' i) t) := And.intro (sub_nonneg.2
    (h.late k.mem (moderate_mono k.moderate (by have := s1 i; positivity) (large i).1.1))) (wide i p t k)
  have mid₀ (i) (p : P) (t) (k : t ∈ (chain p).times N₀.mod ∧ Central (r i) ((chain p).ball N₀ t)) := Mid.of_central (sl i).1.1 ((den_le_size _).trans (sl i).2.2) (sl i).1.2 k.1 k.2
  have mid {i} {p : P} {t} (m : t ∈ (chain p).times (N i).mod) (k : Central (r i) ((chain p).ball (N i) t)) :=
    (Mid.of_central (sl i).1.1 ((den_le_size _).trans (sl i).2.1) (sl i).1.2 m k).mid_pow_modulusChangeTime ((den i).trans (s5 i))
  have back {i} {p : P} {t} (m : t ∈ (chain p).times (N i).mod) := ((chain p).timeChange_timeChange _ (N' i).mod (N i).mod m).trans ((chain p).timeChange_self _ m)
  obtain ⟨U, ρ, unit, oU, hρ, ρl, k⟩ := av.exists_unit h base (hs.pow 5) (fun i => (den i).trans (s5 i)) (fun i => (sl i).2.2.trans (s5 i)) (fun i => (large i).1.1) mid₀
    ((thin hV.2).le fun i p t k => have := win ((mid₀ i p t k).mid_pow_modulusChangeTime ((den i).trans (s5 i))); (abs_of_nonneg this.1).trans_le this.2) hα hβ
  refine ⟨_, u', ⟨(oH.add oU).boundedSize, _, β, ρ, hα.sub (hβ.mul (.const (ψ 0))), hβ, hρ, fun i => ⟨by linarith [s1 i, s5 i, ρl i], by linarith [sl i, s5 i, ρl i]⟩,
    (((thin std).add k).congr fun _ _ _ _ => by unfold average; ring).thinAt⟩, ou'.boundedSize, fun i => (dom i).add_convex (.of_unit (unit i)), ThinOn.thinAt ?_, ?_⟩
  · have h0 : Bounded R fun i => χ i 0 :=
      let ⟨_, _, _, h, e⟩ := weight_early hχ.weight (chain (Divisors.nonempty P).some).dim_ne_zero; h.congr fun i => (e i _ (early_zero _)).symm
    refine ((thin ((S.thin_of_small near).abs.add ((Ord.refl S.e_nonneg).smul hM))).add ((ThinOn.z.smul hb).smul h0.abs)).le fun i p t ⟨m, c⟩ => ?_
    obtain ⟨x, l, k⟩ := J.upto i p _ (mid m c).mem ⟨(win (mid m c)).1, le_add_of_le_of_nonneg (win (mid m c)).2 (εh i p).le⟩
    grw [← l, ← hI i p t m c x (back m ▸ k), ← abs_mul, ← abs_add_three]; exact le_of_eq (congrArg _ (by ring))
  obtain ⟨L, hL, -, near⟩ := near.out
  refine ⟨_, (hL.add hM).mul_negligible hε, fun i p k => (abs_sub_le _ (u i p) _).trans ?_⟩
  have := (J.total i p fun t l => of_not_not fun ne => by
    have m := h.mem (i := i) (p := p) (t := t) (by linarith [V0 i p, εh i p])
    obtain ⟨t', le, c⟩ := k _ (Chain.timeChange_mem_times _ _ _ m) ne
    have m' := (chain p).isLowerSet_times _ le (Chain.timeChange_mem_times _ _ _ m)
    rw [← back m', ((chain p).strictMonoOn_timeChange _ _).le_iff_le (mid m' c).mem m] at le
    linarith [(win (mid m' c)).2, εh i p]).2
  linarith [near i p]
end Grand.Ample.Inner
