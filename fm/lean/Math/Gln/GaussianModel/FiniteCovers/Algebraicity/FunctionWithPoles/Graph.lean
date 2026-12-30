import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.PoleDepthBoundsLeak

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Poles
open Carrier Model Index Set

variable {I : Index} {X : Primes} {L : MarkedPrimeParameters I X} (D : Poles L) (T : Theory I X) {a ε μ t u u' v x ξ θ H : I.K} (ha : 0 < a)
  (ρ : Point D.Res)

abbrev lat := D.total ha ρ.hom 0

def Splits (t ε : I.K) : Prop := ∀ v v', 0 ≤ v → v < v' → ∃ x ∈ Icc v v', (v' - v) * (D.ext ha ρ.hom).failure T t x ≤ ε

theorem mem_box {M : Model I} {z y k} : couple z (couple y k) ∈ M.box (D.lat ha ρ).width t ↔
    z ∈ M.β t ∧ (∀ σ, Conj.get σ y ∈ M.β (L.w + t)) ∧ ∀ q ∈ D.Q, D.res q k ∈ M.β (L.w + L.m + t) := by simp [box_eq]

theorem exists_triple {F : Elements I} (x : F.E ((int I).prod D.Vars)) : ∃ z y k, x = couple z (couple y k) :=
  ⟨Hom.fst _ _ x, Hom.fst _ _ (Hom.snd _ _ x), Hom.snd _ _ (Hom.snd _ _ x), by simp⟩

theorem map_fst_le : (T.piece (D.lat ha ρ) t ξ x).map (.fst _ _) ≤ T.gen.β t :=
  (Noise.map_mono (T.piece_le ..)).trans (by simp)

theorem le_failure (ξ) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    let Y := T.piece (D.lat ha ρ) t ξ x; let κ := (D.ext ha ρ.hom).failure T t x
    x * T.rk.gap (T.gen.β t) (Y.map (.fst _ _)) ≤ κ ∧
    (∀ g, g * T.rk.gap ((Y.pull (.fst _ _) ⊥).map (.snd _ _)) (T.piece (D.sub ha) t ξ (x + g)) ≤ κ) ∧
    ∃ e, Internal e ∧ D.depth a * D.Q.family.mean e ≤ κ ∧ ∀ q γ, (T.marking₂ q (some γ) (ξ + (D.step a).log)).gap
      (T.deep (T.hat (Y.map (.fst _ _))) (share a)) ((T.fits ((D.lat ha ρ).mark none γ) q Y).map (.fst _ _)) ≤
        Fintype.card X.G * e q := by
  intro Y κ
  have B := D.block_total ha ρ.hom 0
  obtain ⟨H₁, H₂, e, h₁, h₂, he, le, k⟩ := B.leave (D.maps_fst ha ρ.hom 0) (Y := Y) (T.ht_piece _ t ξ x) .bot
  have local_ q γ : (T.marking₂ q (some γ) (ξ + (D.step a).log)).gap (T.deep (T.hat (Y.map (.fst _ _))) (share a))
      ((T.fits ((D.lat ha ρ).mark none γ) q Y).map (.fst _ _)) ≤ Fintype.card X.G * -e q := by
    rw [mul_neg]
    refine le_trans ((Finset.single_le_sum (f := fun γ => (T.marking₂ q (some γ) (ξ + (D.step a).log)).gap _
      ((T.fits ((D.lat ha ρ).mark none γ) q Y).map (.fst _ _))) (fun _ _ => Rank.gap_nonneg ..) (Finset.mem_univ γ)).trans_eq ?_)
      (neg_le_neg (k q))
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [T.hat_bot, Rank.gap_bot, Rank.gap_bot, neg_sub, D.log_step ha, add_sub_assoc, Rank.gap_of_ge, T.dim_deep _ _ _ _ B.nonneg B.lt.le]
    refine Noise.map_le_iff.2 fun x h => T.mem_deep.2 ⟨T.map_hat_le _ _ (Noise.app_mem_map _ (T.mem_fits.1 h).1), ?_⟩
    obtain ⟨r, x, rfl⟩ := exists_couple x
    simpa using ((D.mem_fits_total T ha _ _).1 h).2.1
  have pos : 0 ≤ D.depth a * D.Q.family.mean fun q => -e q := mul_nonneg B.pos.le <| Family.mean_nonneg _ fun q _ =>
    nonneg_of_mul_nonneg_right ((Rank.gap_nonneg ..).trans (local_ q 1)) (X.card_pos I)
  have pos' := mul_nonneg hx (T.rk.gap_nonneg (T.gen.β t) (Y.map (.fst _ _)))
  suffices ∀ g, D.depth a * (D.Q.family.mean fun q => -e q) + x * T.rk.gap (T.gen.β t) (Y.map (.fst _ _)) +
      g * T.rk.gap ((Y.pull (.fst _ _) ⊥).map (.snd _ _)) (T.piece (D.sub ha) t ξ (x + g)) ≤ κ from
    ⟨by linarith [this 0], fun g => by linarith [this g], (-e ·), by fun_prop, by linarith [this 0], local_⟩
  intro g
  have E : ((Y.pull (.fst _ _) ⊥).map (.snd _ _)).map (.inr _ _) = Y.pull (.fst _ _) ⊥ := by
    rw [Noise.map_map]
    exact (Noise.map_congr fun x h => prod_ext (by simpa using (Noise.mem_bot.1 (Noise.mem_pull.1 h).2).symm) (by simp)).trans Noise.map_id
  have s := T.stable (D.sub ha) (t := t) x g ((Noise.map_mono (Noise.pull_le.trans (T.piece_le ..))).trans (by simp)) (h₁.map (.snd _ _))
  have e₁ := (D.ext ha ρ.hom).gain_inr 0 T ξ ((Y.pull (.fst _ _) ⊥).map (.snd _ _))
  rw [E, ext_sub] at e₁
  rw [← T.rk.dim_map_of_injective (f := .inr (int I) _) (by simp), E] at s
  rw [Family.mean_neg _, T.rk.gap_of_ge (D.map_fst_le T ha ρ), T.rk.dim_β ht]
  simp only [gain_zero, Pretheory.height] at le
  simp only [κ, Extension.failure, ext_sub]
  linear_combination le + s + e₁ + h₂.nonneg - x * T.rk.dim_map Y (.fst _ _)

variable {ρ} (short : ∀ q, (D.res q ρ).val.size ≤ L.m)

include short in
theorem gap_inl_le {Z} (le : Z ≤ T.gen.β t) (hZ : Z ≤ T.piece (D.line ha) (L.w + t) ξ x) (ht : T.Ht ξ Z H) (lt : x + D.step a < v) :
    v * T.rk.gap (Z.map (.inl _ _)) (T.piece (D.lat ha ρ) t ξ v) ≤ H := by
  obtain ⟨x₁, l₁, l₂⟩ := exists_between (lt_sub_iff_add_lt.2 lt)
  obtain ⟨x₂, l₂, l₃⟩ := exists_between (lt_sub_iff_add_lt.1 l₂)
  obtain ⟨H₂, h₂, l⟩ := D.add_exact T ha ρ.hom 0 ht (T.ht_piece (D.lat ha ρ) t ξ v) fun q hq z h =>
    D.sub_le_total T ha _ _ t ξ l₃ <| D.map_inK_piece_le_piece T ha hq t ξ l₂ <| Noise.app_mem_map _ <| by
      simpa using T.smul_piece_le (D.line ha) ξ (t' := L.w + L.m + t) (by linarith [short q]) l₁ (Noise.smul_mem_smul (D.res q ρ).val (hZ h))
  have := T.le_h0 (D.lat ha ρ) (t := t) v (sup_le (Noise.map_le_iff.2 fun z h => by simpa using le h) (T.piece_le ..)) h₂
  rw [Pretheory.height] at l
  rw [Rank.gap]; linarith

include short in
theorem box_le_lat (t ξ) (lt : a + D.step a < v) : T.gen.box (D.lat ha ρ).width t ≤ T.piece (D.lat ha ρ) t ξ v := by
  obtain ⟨x, l, l'⟩ := exists_between lt
  have := D.gap_inl_le T ha short (x := x - D.step a) (v := v) le_rfl (by
    rw [T.piece_eq_box _ _ _ (by rw [down_line]; linarith)]; simpa using β_mono (by linarith [L.w_pos])) (.β (ξ := ξ) t) (by linarith)
  rw [Extension.total_width, box_prod, box_zero]
  exact sup_le (T.le_iff_gap.2 (nonpos_of_mul_nonpos_right this (by linarith [D.step_pos ha]))) <| Noise.map_le_iff.2 fun y h => by
    rw [Hom.inr_app]; exact D.sub_le_total T ha _ _ t ξ l' ((D.sub_eq_box T ha t ξ l).ge h)

abbrev forget : ((int I).prod D.Vars).Hom (Pairs I X) := .prodMap (.id _) (.fst _ _)

variable (ρ) in
def graph (t ξ u : I.K) : T.gen.Noise (Pairs I X) := (T.piece (D.lat one_pos ρ) t ξ (u - 100⁻¹)).map D.forget

theorem mem_graph {z y} : couple z y ∈ D.graph T ρ t ξ u ↔ ∃ k, couple z (couple y k) ∈ T.piece (D.lat one_pos ρ) t ξ (u - 100⁻¹) := by
  refine Noise.mem_map.trans ⟨fun ⟨x, h, e⟩ => ?_, fun ⟨k, h⟩ => ⟨_, h, by simp⟩⟩
  obtain ⟨z', y', k, rfl⟩ := D.exists_triple x
  obtain ⟨rfl, rfl⟩ : z' = z ∧ y' = y := by simpa using e
  exact ⟨k, h⟩

theorem leg_le (w ξ) (lt : u < v + 100⁻¹) : T.piece L.B w ξ u ≤ T.piece (D.line one_pos) w ξ v := by
  simpa using D.leg_le_line T one_pos w ξ (u := u) (v := v) (by simpa)

theorem le_leg (w ξ) (lt : v + 100⁻¹ < u) : T.piece (D.line one_pos) w ξ v ≤ T.piece L.B w ξ u := by
  simpa using D.line_le_leg T one_pos w ξ (u := u) (v := v) (by simpa)

theorem piece_le_graph (t ξ) (lt : u < u') : .prod ⊥ ((T.piece L.B (L.w + t) ξ u).conj X) ≤ D.graph T ρ t ξ u' := by
  refine Noise.le_iff.2 fun x k => ?_
  obtain ⟨z, y, rfl⟩ := exists_couple x
  obtain ⟨rfl, h⟩ : z = 0 ∧ y ∈ (T.piece L.B (L.w + t) ξ u).conj X := by simpa using k
  refine (D.mem_graph T).2 ⟨0, D.sub_le_total T _ _ _ t ξ (v := (u + 2 * u') / 3 - 100⁻¹) (by linarith) ?_⟩
  exact D.conj_le T _ t ξ (v := (u + u') / 2 - 100⁻¹) (by linarith)
    (Noise.mem_map.2 ⟨y, Noise.conj_mono (D.leg_le T _ ξ (by linarith)) h, by simp⟩)

include short in
theorem graph_vanishes {Z} (le : Z ≤ T.gen.β t) (hZ : Z ≤ T.piece L.B (L.w + t) 0 u) (ht : T.Ht 0 Z H) (hu : 2⁻¹ ≤ u)
    (lt : u + 2 * D.step 1 < u') : T.rk.gap (Z.prod ⊥) (D.graph T ρ t 0 u') ≤ 3 * H := by
  have pos := D.step_pos one_pos
  have := D.gap_inl_le T one_pos short (x := u - 100⁻¹ + D.step 1) (v := u' - 100⁻¹) le (hZ.trans (D.leg_le T _ 0 (by linarith))) ht (by linarith)
  have e : Z.prod ⊥ = (Z.map (.inl _ _)).map D.forget := by
    rw [Noise.prod, Noise.map_bot, sup_bot_eq, Noise.map_map]; exact Noise.map_congr (by simp)
  grw [e, graph, Rank.gap_map_le]
  nlinarith [T.rk.gap_nonneg (Z.map (.inl _ _)) (T.piece (D.lat one_pos ρ) t 0 (u' - 100⁻¹))]

theorem graph_unique {V η φ g} (split : D.Splits T one_pos ρ t ε) (rigid : D.Rigid T one_pos t V η φ) (bd : D.Bounds T one_pos μ)
    (ht : t ∈ Icc 0 L.w) (hu : 25⁻¹ ≤ u) (hV : u + θ ≤ V) (le : u + θ ≤ u') (hθ : 16 * D.step 1 ≤ θ) (pg : 0 < g) (hg : 8 * g ≤ θ) (ξ σ) :
    T.rk.gap (((D.graph T ρ t ξ u).pull Pairs.z ⊥).map (Pairs.y σ)) (T.piece L.B (L.w + t) ξ u') ≤
      64 * ε / θ ^ 2 + Fintype.card X.G * (16 * g / θ * μ + η / g) := by
  have pθ : 0 < θ := by linarith
  obtain ⟨x, ⟨x₁, x₂⟩, fail⟩ := split (u - 100⁻¹ + θ / 8) (u - 100⁻¹ + θ / 8 + θ / 8) (by linarith) (by linarith)
  obtain ⟨v, v₁, v₂, reg⟩ := T.exists_regular (D.line one_pos) (u := u - 100⁻¹ + θ / 2) (u' := u - 100⁻¹ + θ / 2 + θ / 2)
    (L.w + t) ξ pg (by linarith)
  have l₀ := (D.le_failure T one_pos ρ ξ (x := x) ht.1 (by linarith)).2.1 (θ / 8)
  set N := ((T.piece (D.lat one_pos ρ) t ξ x).pull (.fst _ _) ⊥).map (.snd _ _)
  have l₁ : T.rk.gap N (T.piece (D.sub one_pos) t ξ (x + θ / 8)) ≤ 64 * ε / θ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith [mul_le_mul_of_nonneg_left l₀ pθ.le]
  set K := T.piece (D.line one_pos) (L.w + t) ξ (v - g)
  have l₂ : T.rk.gap (D.pure T one_pos t ξ v) (K.conj X) ≤ Fintype.card X.G * (16 * g / θ * μ + η / g) := by
    have r := reg ξ ξ (v + g) le_rfl (v - g) le_rfl
    rw [add_sub_cancel_left, show 8 * g / (θ / 2) = 16 * g / θ by field] at r
    grw [← T.corank_nonneg _ _ _ (u - 100⁻¹ + θ / 2 + θ / 2), bd.corank_le ξ ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith)] at r
    have s := rigid.sub_le (v := v) (v' := v + g) ξ (by linarith) (by linarith)
    have c := T.h1_convex (D.line one_pos) (L.w + t) ξ (v + g) v
    rw [gap_ys_piece_eq_dim_sub, Rank.dim_conj] at s
    rw [Pretheory.corank, base_width, box_zero] at c
    rw [T.rk.gap_of_ge (Y := D.pure ..) (Noise.le_pull_iff.2 ⟨Noise.conj_mono ((T.piece_le ..).trans (by simp)), D.conj_le T _ t ξ (by linarith)⟩),
      Rank.dim_conj]
    obtain ⟨η, rfl⟩ : ∃ e, η = e * g := ⟨_, (div_mul_cancel₀ _ pg.ne').symm⟩
    rw [mul_div_cancel_right₀ _ pg.ne']
    refine le_of_mul_le_mul_left ?_ pg
    linear_combination s + rigid.ge (v := v) ⟨by linarith, by linarith⟩ + rigid.le (v := v + g) ⟨by linarith, by linarith⟩ +
      (Fintype.card X.G : I.K) * c + (Fintype.card X.G * g) * r
  refine (T.rk.gap_triangle _ ((T.piece (D.sub one_pos) t ξ (x + θ / 8)).map (D.y σ)) _).trans (add_le_add
    (le_trans (T.rk.gap_mono ?_ le_rfl) ((T.rk.gap_map_le ..).trans l₁)) (le_trans (T.rk.gap_mono ?_ ?_) ((T.rk.gap_map_le _ _ (Conj.get σ)).trans l₂)))
    <;> refine Noise.map_le_iff.2 fun y h => ?_
  · obtain ⟨z, y, rfl⟩ := exists_couple y
    obtain ⟨h, rfl⟩ : couple z y ∈ D.graph T ρ t ξ u ∧ z = 0 := by simpa using h
    obtain ⟨k, h⟩ := (D.mem_graph T).1 h
    exact Noise.mem_map.2 ⟨_, Noise.app_mem_map _ (Noise.mem_pull.2 ⟨T.piece_mono _ ξ le_rfl (by linarith) h, by simp⟩), by simp⟩
  · obtain ⟨y, k, rfl⟩ := exists_couple y
    have := T.piece_le _ _ _ _ h
    rw [sub_width, box_eq, Noise.mem_prod, fst_couple] at this
    exact Noise.mem_map.2 ⟨y, Noise.mem_pull.2 ⟨this.1, by simpa using D.drop_sub T _ (v' := v) (by linarith) h⟩, by simp⟩
  · exact D.le_leg T _ ξ (by linarith) (Noise.mem_conj.1 h σ)

theorem graph_total (split : D.Splits T ha ρ t ε) (ht : 0 ≤ t) : ∃ Y : I.N → T.gen.Noise (Pairs I X), Internal Y ∧
    ∀ j, T.rk.gap (T.gen.β t) ((Y j).map Pairs.z) ≤ (100 * a) ^ 2 * ε ∧ ∀ ξ : I.K, |ξ - j.val| ≤ a.log → Y j ≤ D.graph T ρ t ξ 25⁻¹ := by
  have pos : 0 < (100 * a)⁻¹ := by positivity
  obtain ⟨x, ⟨x₁, x₂⟩, fail⟩ := split _ _ pos.le (lt_add_of_pos_right _ pos)
  refine ⟨fun j => (T.piece (D.lat ha ρ) t j.val x).map D.forget, by fun_prop, fun j => ⟨?_, fun ξ h => ?_⟩⟩
  · have := (D.le_failure T ha ρ j.val (x := x) ht (by linarith)).1
    rw [Noise.map_map, Noise.map_congr (g := .fst _ _) (by simp), ← inv_mul_le_iff₀ (by positivity), ← inv_pow, sq, mul_assoc]
    rw [add_sub_cancel_left] at fail
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right x₁ (Rank.gap_nonneg ..)).trans this) pos.le).trans fail
  · obtain ⟨r, pr, e⟩ := K.exists_log_eq h
    rw [← e, abs_le, ← K.log_inv, K.log_le_log_iff (inv_pos.2 ha) pr, K.log_le_log_iff pr ha] at h
    have m := D.maps_turn ha ρ.hom 0 one_pos 1 (s := r) (by linarith [h.2]) ((inv_le_iff_one_le_mul₀ ha).1 h.1)
    rw [Marking.turn_one] at m
    have := T.map_piece_le m j.val (t := t) (t' := t) (u := x) (u' := 25⁻¹ - 100⁻¹) (by simp +contextual [Noise.map_le_iff, box_eq])
      (by rw [mul_inv] at x₂; linarith [h.1])
    rw [e, add_sub_cancel] at this
    exact Noise.map_le_iff.2 fun y h => Noise.mem_map.2 ⟨_, this (Noise.app_mem_map _ h), by simp⟩

include short in
theorem graph_pole (split : D.Splits T one_pos ρ t ε) (ht : t ∈ Icc 0 (L.P ^ 3)) {σ} (ne : σ ≠ 1) {Δ : I.K} (pΔ : 0 < Δ)
    (le : 2 * Δ ≤ D.step 1) (small : D.step 1 < 100⁻¹) (c : I.P → I.K) (hc : Internal c) : ∃ q ∈ D.Q,
    let Γ := (D.graph T ρ t 0 25⁻¹).map (Pairs.z.prod (q.ofSize L.m • (Pairs.y 1 - Pairs.y σ))) ⊔
      .prod ⊥ (T.piece L.B (L.w + 3 * L.P ^ 3) 0 25⁻¹)
    (T.marking₂ q (some 1) Δ.log).gap (T.loc.β t)
      (((T.hat Γ).pull (.snd _ _ - (D.res q ρ).val • .fst _ _) (q.ofSize L.m • T.loc.β (2 * L.w))).map (.fst _ _)) + c q ≤
        100 * ε * (100 + Fintype.card X.G / (D.Q.card.val * Δ)) + D.Q.family.mean c := by
  obtain ⟨x, ⟨x₁, x₂⟩, fail⟩ := split 100⁻¹ 50⁻¹ (by norm_num) (by norm_num)
  obtain ⟨l₁, -, e, he, l₂, l₃⟩ := D.le_failure T one_pos ρ 0 (x := x) ht.1 (by linarith)
  set Y := T.piece (D.lat one_pos ρ) t 0 x
  have ps := D.step_pos one_pos; have pc := D.card_pos; have pn := X.card_pos I
  obtain ⟨q, hq, l₄⟩ := D.Q.family.exists_le_mean fun q => Fintype.card X.G / (D.Q.card.val * Δ) * (D.depth 1 * e q) + c q
  rw [D.Q.mem_family] at hq
  simp (disch := fun_prop) only [D.Q.family.mean_linear] at l₄
  refine ⟨q, hq, ?_⟩
  intro Γ
  let n : ((int I).prod D.Vars).Hom (int I) := (q.ofSize L.m • (D.y 1 - D.y σ) + D.k q).comp (.snd _ _)
  have into : Y.map ((Hom.fst _ _).prod n) ≤ Γ := Noise.map_le_iff.2 fun y h => Noise.mem_sup.2
    ⟨_, Noise.app_mem_map _ (Noise.app_mem_map _ (T.piece_mono _ 0 le_rfl (by linarith) h)), couple 0 (D.k q (Hom.snd _ _ y)), by
      simpa using D.le_leg T (L.w + 3 * L.P ^ 3) 0 (v := (x + D.step 1 + 6 / 100) / 3) (u := 25⁻¹) (by linarith) <|
        T.piece_mono _ 0 (by unfold MarkedPrimeParameters.m; linarith [ht.2]) (by linarith) <|
          D.k_le T one_pos _ _ hq t 0 (v' := (x + D.step 1 + 3 / 100) / 2) (by linarith) (Noise.app_mem_map _ h), by simp [n]⟩
  have l₅ := T.gap_shallow q (some 1) (0 + (D.step 1).log) (a := share 1) (by norm_num [share]) (div_pos pΔ ps)
    (by unfold share; field_simp; linarith) (Y := (Y.map ((Hom.fst _ _).prod n)).prod (T.gen.β (2 * L.w)))
    ((Hom.fst _ _).comp (.fst _ _)) ((Hom.snd _ _ - (D.res q ρ).val • Hom.fst _ _).comp (.fst _ _) - q.ofSize L.m • .snd _ _)
    (Z := Y.map (.fst _ _)) (by rw [← Noise.map_map, Noise.map_fst, Noise.map_map]; exact (Noise.map_congr (by simp)).le)
  replace l₅ := l₅.trans <| le_trans (Rank.gap_mono _ le_rfl <| Noise.map_le_iff.2 fun x h => by
    obtain ⟨z, y, k, rfl⟩ := D.exists_triple x
    obtain ⟨h, o₁, o₂, r, E⟩ := (D.mem_fits_total T _ _ _).1 h
    obtain ⟨b₁, b₂, b₃⟩ := (D.mem_box one_pos ρ).1 (T.hat_box _ t ▸ T.hat_mono (T.piece_le ..) h)
    replace E : D.res q k - (D.res q ρ).val • z = q.ofSize L.m • r := by simpa using E
    have b₄ : r ∈ T.loc.β (L.w + t) := β_mono (by simp [add_right_comm]) <| cancel (q.ofSize_ne_zero _) <|
      E ▸ sub_mem (b₃ q hq) (smul_mem b₁ (by linarith [short q, L.w_pos]))
    have b₅ := add_mem (sub_mem (b₂ 1) (b₂ σ)) b₄
    have o₃ := T.mem_O_of_smul (t := share 1) (q.ofSize_ne_zero L.m) b₅ <| by
      convert sub_mem (T.app_mem_O (D.k q - q.ofSize L.m • D.y σ) o₂) (T.smul_mem_O (D.res q ρ).val o₁) using 1
      simp [ne, ← E]; module
    have m := T.map_hat_le _ Y (Noise.app_mem_map ((Hom.fst _ _).prod n) h)
    have E : n (couple z (couple y k)) = (D.res q ρ).val • z + q.ofSize L.m • (Conj.get 1 y - Conj.get σ y + r) := by
      simp [n, ← E]; module
    generalize Conj.get 1 y - Conj.get σ y + r = r at *
    rw [Hom.prod_app, E, fst_couple] at m
    refine Noise.mem_map.2 ⟨couple (couple z ((D.res q ρ).val • z + q.ofSize L.m • r)) r, ?_, by simp⟩
    simpa [m, o₁, o₃, add_mem (T.smul_mem_O _ o₁) (T.smul_mem_O _ o₃)] using
      β_mono (w' := 2 * L.w) (by linarith [ht.2, show L.P ^ 3 ≤ L.w by simpa using L.pow_le_w 1 3]) b₅) (l₃ q 1)
  rw [K.log_div pΔ ps, zero_add, add_sub_cancel, ← le_div_iff₀' (div_pos pΔ ps),
    show Fintype.card X.G * e q / (Δ / D.step 1) = Fintype.card X.G / (D.Q.card.val * Δ) * (D.depth 1 * e q) by rw [step]; field] at l₅
  have l₆ := T.gap_hat_le q (some 1) Δ.log (T.gen.β t) (Y.map (.fst _ _))
  rw [T.hat_beta] at l₆
  refine (add_le_add_left ((Rank.gap_triangle _ _ _ _).trans (add_le_add l₆ (le_trans (Rank.gap_mono _ le_rfl ?_) l₅))) _).trans ?_
  · refine Noise.map_le_iff.2 fun x h => ?_
    simp only [Noise.mem_pull, T.hat_prod, Noise.mem_prod, T.hat_beta, Noise.mem_bot] at h
    exact Noise.mem_map.2 ⟨_, Noise.mem_pull.2 ⟨T.hat_mono into h.1.1,
      Noise.mem_smul.2 ⟨_, h.1.2, Eq.symm (by simpa [sub_eq_zero] using h.2)⟩⟩, by simp⟩
  · linarith [mul_le_mul_of_nonneg_right x₁ (T.rk.gap_nonneg (T.gen.β t) (Y.map (.fst _ _))),
      mul_le_mul_of_nonneg_left (show D.depth 1 * D.Q.family.mean e ≤ 100 * ε by linarith) (div_pos pn (mul_pos pc pΔ)).le]

end FiniteCoverTheory.DivisibilityMarkings.Poles
