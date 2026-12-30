import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Defs
import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Residue.DivisibilityMarkings

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Residue
open Carrier Model Index Set MarkedPrimeParameters

variable {I : Index} {X : Primes} {T : Theory I X} {L : MarkedPrimeParameters I X} {S : Set I.P} (G : Graph T L S) {A B C : Carrier I}
  {t t' ξ u u' b : I.K}

theorem gap_glue {M : Model I} (r : M.Rank) (f : A.Hom B) (Y Z : M.Noise A) : r.gap (Y.map f) ((Y ⊓ Z).map f) ≤
    r.gap (Y.map f) (Z.map f) + r.gap ((Y ⊔ Z).pull f ⊥) (Y.pull f ⊥ ⊔ Z.pull f ⊥) := by
  have h₁ := r.dim_map (Y ⊔ Z) f
  have h₂ := r.dim_map (Y ⊓ Z) f
  rw [Noise.map_sup] at h₁
  rw [show (Y ⊓ Z).pull f ⊥ = Y.pull f ⊥ ⊓ Z.pull f ⊥ by ext; simp; tauto] at h₂
  rw [r.gap_of_ge (Noise.map_mono inf_le_left), Rank.gap]
  linarith [r.dim_map Y f, r.dim_map Z f, r.dim_sup_add_inf Y Z, r.dim_sup_add_inf (Y.pull f ⊥) (Z.pull f ⊥),
    r.dim_le_add_gap ((Y ⊔ Z).pull f ⊥) (Y.pull f ⊥ ⊔ Z.pull f ⊥)]

theorem pull_sup_le {M : Model I} (Y : M.Noise (A.prod B)) (K : M.Noise B) :
    (Y ⊔ .prod ⊥ K).pull (.fst A B) ⊥ ≤ .prod ⊥ ((Y.pull (.fst A B) ⊥).map (.snd A B) ⊔ K) := by
  refine Noise.le_iff.2 fun x h => ?_
  obtain ⟨h, zero⟩ := Noise.mem_pull.1 h
  obtain ⟨y, hy, k, hk, rfl⟩ := Noise.mem_sup.1 h
  rw [Noise.mem_prod, Noise.mem_bot] at hk
  refine Noise.mem_prod.2 ⟨zero, ?_⟩
  rw [Hom.app_add]
  exact Noise.add_mem_sup (Noise.app_mem_map _ (Noise.mem_pull.2 ⟨hy, by simpa [hk.1] using zero⟩)) hk.2

theorem gap_unique {p γ δ} {V : T.gen.Noise A} {f : A.Hom B}
    (same : (T.marking₂ p γ δ).Same (T.hat (V.pull f ⊥)) ((T.hat V).pull f ⊥)) (W : T.loc.Noise A) (g : A.Hom C) (K) :
    (T.marking₂ p γ δ).gap ((W.pull f ⊥).map g) (T.hat K) ≤ (T.marking₂ p γ δ).gap W (T.hat V) + T.rk.gap ((V.pull f ⊥).map g) K := by
  refine (Rank.gap_triangle _ _ _ _).trans (add_le_add ((Rank.gap_map_le _ _ _ _).trans ?_) (T.gap_map_hat_le _ _ _ _ _ _))
  rw [Rank.Same.rfl.gap_eq same]
  simpa using (T.marking₂ p γ δ).gap_pull_le W (T.hat V) ⊥ ⊥ f

@[local fun_prop] theorem internal_V {Z : Type*} [Plots I Z] {ξ : Z → I.K} (h : Exact ξ) : Internal fun x => G.V t (ξ x) u :=
  ⟨fun hp => G.internal t u ⟨h.out.comp hp.internal⟩⟩

theorem V_mono (le : t ≤ t') (lt : u < u') : G.V t ξ u ≤ G.V t' ξ u' := by
  simpa using G.smul_le (N := 1) ξ (by simpa using le) lt

theorem inv_le : L.P⁻¹ ≤ G.θ := G.le_θ.trans (pow_le_of_le_one G.slight.pos.le G.slight.lt_one.le (by norm_num))

theorem widths (hb : b = L.ℓ ^ 2 * L.P) :
    0 < b ∧ b ≤ b / G.θ ∧ 4 * (b / G.θ) ≤ L.P / G.θ ^ 2 ∧ L.P / G.θ ^ 2 ≤ L.P ^ 2 ∧ 2 * L.P ^ 2 ≤ L.w := by
  have pos := G.slight.pos; have hP := L.P_pos; have hℓ := L.ℓ_pos
  subst hb
  refine ⟨by positivity, le_div_self (by positivity) pos G.slight.lt_one.le, ?_, ?_, by simpa using L.pow_le_w 2 2⟩
  · have := (((Mild.ofNat 4).mul (L.mild_ℓ.pow 2)).mul_slight G.slight).lt_one
    field_simp; linarith
  · rw [div_eq_mul_inv, sq L.P]; gcongr
    exact inv_le_of_inv_le₀ hP (G.le_θ.trans (pow_le_pow_of_le_one pos.le G.slight.lt_one.le (by norm_num)))

theorem mild_card : L.Mild (Fintype.card X.G) := .of_le _ (Nat.cast_pos.2 Fintype.card_pos) le_rfl

theorem gap_values (hb : b ∈ Ioc 0 (L.P / G.θ ^ 2)) (hu : 20⁻¹ ≤ u) {Y}
    (h : Y ≤ G.V b ξ 25⁻¹ ⊔ .prod ⊥ ((T.piece L.B (L.w + b) ξ u).conj X)) (σ) :
    T.rk.gap (((Y.pull Pairs.z ⊥).map (.snd _ _)).map (Conj.get σ)) (T.piece L.B (L.w + b) ξ u) ≤ G.θ ^ 2 := by
  have := Noise.map_mono (f := .snd _ _) ((Noise.pull_mono h le_rfl).trans (pull_sup_le _ _))
  rw [Noise.map_snd] at this
  refine (T.rk.gap_mono (Noise.map_mono this) le_rfl).trans ?_
  rw [Noise.map_sup, Noise.map_map]
  refine (T.rk.gap_sup_le _ _ _).trans (add_le_of_le_of_nonpos (G.unique ξ σ hb (by norm_num) ?_) ?_)
  · linarith [G.slight.lt_inv (.ofNat 100)]
  · exact (T.rk.gap_of_le (Noise.map_le_iff.2 fun _ k => Noise.mem_conj.1 k σ)).le

theorem exists_period (E : L.Efficient T) (hb : b = L.ℓ ^ 2 * L.P) : ∃ η, L.Slight η ∧ ∃ Y : T.gen.Noise (Pairs I X),
    T.rk.gap (T.gen.β b) (Y.map Pairs.z) ≤ η * L.P ∧ ∀ ξ ∈ Icc 0 (L.P + 1), ∀ u > 2 / 5, Y ≤ G.V b ξ u := by
  obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := widths G hb
  replace hb : b ∈ Ioc 0 (L.P / G.θ ^ 2) := ⟨b₀, by linarith⟩
  obtain ⟨Y, iY, hY⟩ := G.total hb
  obtain ⟨u, hu, η, sη, indep⟩ := independent E (w := L.w + b) ⟨by linarith, by linarith⟩ G.slight (inv_le G)
  obtain ⟨K, iK, hK⟩ : ∃ K : I.N → T.gen.Noise (int I), Internal K ∧ ∀ i, T.piece L.B (L.w + b) i.val u = K i :=
    ⟨fun i => T.piece L.B (L.w + b) i.val u, by fun_prop, fun _ => rfl⟩
  simp only [hK] at indep
  obtain ⟨W, iW, hW⟩ : ∃ W : I.N → T.gen.Noise (Pairs I X), Internal W ∧ ∀ j, W j = Y j ⊔ .prod ⊥ ((K j).conj X) :=
    ⟨fun j => Y j ⊔ .prod ⊥ ((K j).conj X), by fun_prop, fun _ => rfl⟩
  have mem {j x} (h : x ∈ (K j).conj X) : couple 0 x ∈ W j := hW j ▸ Noise.mem_sup_right (by simpa using h)
  let O := (T.gen.β b).prod ((T.gen.β (L.w + b)).conj X)
  have step (j : I.N) (hj : j.val ≤ 2 * L.P) :
      T.rk.gap ((O.iInf j W).map Pairs.z) ((O.iInf (j + 1) W).map Pairs.z) ≤ G.θ + Fintype.card X.G * η := by
    rw [Noise.iInf_succ iW]
    refine (gap_glue _ _ _ _).trans (add_le_add ((T.rk.gap_mono ((Noise.map_mono Noise.iInf_le_left).trans Noise.map_fst.le)
      (Noise.map_mono (hW j ▸ le_sup_left))).trans (hY j).1) ?_)
    have := pull_sup_le (O.iInf j W ⊔ Y j) ((K j).conj X)
    rw [sup_assoc, ← hW] at this
    refine (T.rk.gap_mono this (Z' := .prod ⊥ (((T.gen.β (L.w + b)).iInf j K ⊔ K j).conj X)) ?_).trans ?_
    · refine Noise.le_iff.2 fun x h => ?_
      obtain ⟨z, y, rfl⟩ := exists_couple x
      rw [Noise.mem_prod, fst_couple, snd_couple, Noise.mem_bot, Noise.conj_sup, Noise.mem_sup] at h
      obtain ⟨rfl, y, hy, k, hk, rfl⟩ := h
      simp only [Noise.mem_conj, Noise.mem_iInf iK] at hy
      refine Noise.mem_sup.2 ⟨couple 0 y, Noise.mem_pull.2 ⟨?_, by simp⟩, _, Noise.mem_pull.2 ⟨mem hk, by simp⟩, by simp⟩
      exact (Noise.mem_iInf iW).2 ⟨by simpa [O] using fun σ => (hy σ).1, fun i lt => mem (Noise.mem_conj.2 fun σ => (hy σ).2 i lt)⟩
    rw [Rank.gap_prod, Rank.gap_self, zero_add]
    refine (T.rk.gap_sup_le _ _ _).trans (add_le_of_le_of_nonpos ?_ (T.rk.gap_of_le (Noise.conj_mono le_sup_right)).le)
    refine (T.rk.gap_conj_le _).trans ((Finset.sum_le_sum fun σ _ => indep j hj _ ?_ fun i lt near => ?_).trans (by simp))
    · have : O.iInf j W ⊔ Y j ≤ O := sup_le Noise.iInf_le_left (((hY j).2 j.val
        (by simpa using Index.K.log_nonpos G.slight.pos G.slight.lt_one.le)).trans (G.le_prod _ _ _))
      refine (Noise.map_mono ((Noise.map_mono (Noise.pull_le.trans this)).trans Noise.map_snd.le)).trans ?_
      exact Noise.map_le_iff.2 fun _ k => Noise.mem_conj.1 k σ
    · rw [← hK]
      refine gap_values G hb hu.1 (sup_le ((Noise.iInf_le W lt).trans ?_) (le_sup_of_le_left ((hY j).2 _ near))) σ
      rw [hW, hK]
      exact sup_le_sup_right ((hY i).2 _ (by simpa using (abs_nonneg _).trans near)) _
  have se := G.slight.add (mild_card.mul_slight sη)
  have last : ((L.P + 1).ceil + 1).val ≤ 2 * L.P := by
    push_cast; linarith [Index.K.ceil_lt_add_one (a := L.P + 1) (by linarith [L.P_pos]), L.large_P.ofNat_le 3]
  refine ⟨_, (Mild.ofNat 2).mul_slight se, O.iInf ((L.P + 1).ceil + 1) W, ?_, fun ξ hξ v hv => ?_⟩
  · have := T.rk.gap_chain ((L.P + 1).ceil + 1) fun j => (O.iInf j W).map Pairs.z
    rw [Noise.iInf_zero iW, Noise.map_fst] at this
    refine this.trans ((N.sum_le _ fun j lt => step j ((N.val_mono lt.le).trans last)).trans ?_)
    linarith [mul_le_mul_of_nonneg_right last se.pos.le]
  · have c₁ := ξ.le_ceil; have c₂ := Index.K.ceil_lt_add_one hξ.1
    refine (Noise.iInf_le (j := ξ.ceil) W (N.lt_add_one_iff.2 (Index.K.ceil_le_iff.2 (hξ.2.trans (Index.K.le_ceil _))))).trans ?_
    rw [hW, ← hK]
    refine sup_le (((hY _).2 ξ ?_).trans (V_mono G le_rfl (by linarith))) (le_trans ?_ (G.piece_le b ξ hv))
    · rw [← Index.K.log_inv]
      exact le_trans (abs_le.2 ⟨by linarith, by linarith⟩) G.slight.large_inv.log.one_le
    · gcongr
      exact ker_ceil le_rfl c₁ c₂ (by linarith [hu.1]) (by linarith [hu.2])

theorem le_dim_inf {M : Model I} (r : M.Rank) {Y : M.Noise (Pairs I X)} {Z : M.Noise (int I)} {w s₀ s₁}
    (hY : Y ≤ (M.β b).prod ((M.β w).conj X)) (hZ : .prod ⊥ (Z.conj X) ≤ Y) (h₀ : s₀ ≤ b) (h₁ : s₁ ≤ w) :
    s₀ - r.gap (M.β b) (Y.map Pairs.z) + Fintype.card X.G * (s₁ - r.gap (M.β w) Z) ≤
      r.dim ((M.β s₀).prod ((M.β s₁).conj X) ⊓ Y) := by
  have k₁ : r.gap ((M.β s₀).prod ((M.β s₁).conj X)) Y ≤ r.gap ((M.β b).prod ((M.β w).conj X)) Y := by gcongr
  have k₂ := r.dim_mono ((Noise.le_pull_iff (f := Pairs.z) (Z := ⊥)).2 ⟨hZ, Noise.map_fst.le⟩)
  rw [r.gap_of_ge hY, r.gap_eq] at k₁
  simp only [Rank.dim_prod, Rank.dim_conj, Rank.dim_bot] at k₁ k₂
  have box (s) : s ≤ r.dim (M.β s) := r.dim_β_eq_max s ▸ le_max_left _ _
  have := mul_le_mul_of_nonneg_left (add_le_add (box s₁) (r.dim_le_add_gap (M.β w) Z)) (Fintype.card X.G).cast_nonneg
  linarith [r.dim_map Y Pairs.z, r.dim_le_add_gap (M.β b) (Y.map Pairs.z), box s₀]

set_option maxHeartbeats 1000000 in
theorem exists_vector (E : L.Efficient T) : ∃ η, L.Slight η ∧ ∀ᶠ p in (PrimeSet.window L.P).family.ae, p.Has X.Split →
    ∃ (A₀ : I.Z) (A : X.G → I.Z), A₀ ≠ 0 ∧ A₀.size ≤ η * L.P ∧ (∀ σ, (A σ).size ≤ L.ℓ ^ 2 * L.P) ∧
      ∀ γ (N : I.Z), N.size ≤ L.ℓ * L.P → (T.marking₂ p (some γ) (L.P / (L.ℓ ^ 11 * L.w)).log).gap
        ((N • T.loc.β L.ℓ).map (Pairs.line A₀ fun σ => A (σ * γ⁻¹))) (T.hat (G.V (L.P / G.θ ^ 2) 0 (3 / 4))) ≤ (L.ℓ ^ 2)⁻¹ := by
  have pos := G.slight.pos; have hP := L.P_pos; have hℓ := L.ℓ_pos; have one := L.large_ℓ.one_le
  obtain ⟨b, hb⟩ : ∃ b, b = L.ℓ ^ 2 * L.P := ⟨_, rfl⟩
  obtain ⟨b₀, b₁, b₂, b₃, b₄⟩ := widths G hb
  have b₅ : L.P ≤ L.ℓ * L.P := le_mul_of_one_le_left hP.le one
  have b₆ : L.ℓ * L.P ≤ b := by rw [hb]; gcongr; exact le_self_pow₀ one two_ne_zero
  obtain ⟨η₁, s₁, Y, gapY, hY⟩ := exists_period G E hb
  obtain ⟨η₂, s₂, t, ⟨t₁, t₂⟩, u, ⟨u₁, u₂⟩, H, hH, Z, box, gapZ, hZ, n, hn, long⟩ := exists_count E G.slight (inv_le G) hb
  obtain ⟨η, s, hη⟩ : ∃ η, L.Slight η ∧ η = _ := ⟨_, s₁.add (mild_card.mul_slight ((Mild.ofNat 3).mul_slight s₂)), rfl⟩
  have short : η * L.P ≤ b := by linarith [mul_le_of_le_one_left hP.le s.lt_one.le]
  have room := mul_pos s₂.pos hP
  have small : G.θ < 100⁻¹ := G.slight.lt_inv (.ofNat 100)
  have big : 0 < T.rk.dim ((T.gen.β (η * L.P)).prod ((T.gen.β (H - η₂ * L.P)).conj X) ⊓ (Y ⊔ .prod ⊥ (Z.conj X))) := by
    refine lt_of_lt_of_le ?_ (le_dim_inf T.rk (w := L.w + b) (sup_le ((hY 0 ⟨le_rfl, by linarith⟩ 1 (by norm_num)).trans
      (G.le_prod _ _ _)) (Noise.prod_mono bot_le (Noise.conj_mono box))) le_sup_right short (by linarith))
    have card := (mild_card (L := L)).pos
    rw [hη]
    linarith [T.rk.gap_mono (le_refl (T.gen.β b)) (Noise.map_mono (f := Pairs.z) (le_sup_left (a := Y) (b := .prod ⊥ (Z.conj X)))),
      mul_le_mul_of_nonneg_left gapZ card.le, mul_pos card room]
  obtain ⟨_, ht⟩ := G.ht (t + b)
  have typ := Pretheory.Typical.forall_lt (δ := fun _ => -I.logU) (n := n)
    (Y := fun k => (G.V (t + b) (k.val * G.θ) (u + 2 * G.θ)).pull Pairs.z ⊥)
    (Z := fun k => (T.hat (G.V (t + b) (k.val * G.θ) (u + 2 * G.θ))).pull Pairs.z ⊥)
    fun k lt => (typical (ht _ _) (hn k lt)).pull _ .bot
  refine ⟨η, s, ?_⟩
  filter_upwards [G.vector, long, (Family.ae_iff _).2 typ] with p vector long same split
  obtain ⟨A₀, A, ne, size₀, size, deep⟩ := vector split (t := t) (u := u + G.θ) (short.trans t₁) (by linarith) (by linarith)
    inf_le_left big fun ξ hξ => inf_le_right.trans (sup_le ((hY ξ hξ (u + G.θ / 2) (by linarith)).trans (V_mono G t₁ (by linarith)))
      ((Noise.prod_mono le_rfl (Noise.conj_mono (hZ ξ hξ))).trans (G.piece_le t ξ (by linarith))))
  have ne₀ : A₀ ≠ 0 := by
    rintro rfl
    obtain ⟨σ, hσ⟩ := Function.ne_iff.1 (ne.resolve_left (· rfl))
    refine absurd (long (A σ) hσ fun k lt => ?_) (by linarith [size σ hσ])
    refine (Rank.gap_mono _ ?_ le_rfl).trans ((gap_unique (same k lt _) ((T.loc.β b).map (Pairs.line 0 A)) (Pairs.y σ) _).trans
      (add_le_of_nonpos_of_le ?_ (G.unique _ σ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))))
    · exact Noise.smul_le_iff.2 fun x h => Noise.mem_map.2 ⟨_, Noise.mem_pull.2 ⟨Noise.app_mem_map _ h, by simp⟩, by simp⟩
    · refine le_of_forall_gt_imp_ge_of_dense fun e he => ?_
      have := deep 1 (k.val * G.θ) (N := 1) (t' := t + b) (u' := u + 2 * G.θ) (η := min G.θ (e / b)) (δ := -I.logU) b₀.le
        (by simp) (by linarith) (by linarith) ⟨by positivity, (min_le_left _ _).trans (by linarith)⟩
        (le_add_of_nonneg_of_le (mul_nonneg k.val_nonneg pos.le) (neg_logU_le_log _))
      simp only [one_smul, inv_one, mul_one] at this
      exact this.trans ((le_div_iff₀ b₀).1 (min_le_right _ _))
  refine ⟨A₀, A, ne₀, size₀ ne₀, fun σ => hb ▸ ?_, fun γ N hN => ?_⟩
  · by_cases h : A σ = 0
    · simpa [h] using b₀.le
    · linarith [size σ h]
  · have : (L.ℓ ^ 3)⁻¹ ≤ 10⁻¹ := inv_anti₀ (by norm_num) ((L.large_ℓ.pow three_ne_zero).ofNat_le 10)
    refine (deep γ 0 (η := (L.ℓ ^ 3)⁻¹) hℓ.le (by linarith [L.ℓ_le_P]) b₃ (by linarith) ⟨by positivity, by linarith⟩
      (le_of_eq ?_)).trans (le_of_eq (by field_simp))
    rw [zero_add]; congr 1; field_simp

theorem gap_line {A₀ : I.Z} {A : X.G → I.Z} {Z H} (hb : b = L.ℓ ^ 2 * L.P) (size₀ : A₀.size ≤ b) (size : ∀ σ, (A σ).size ≤ b)
    (box : Z ≤ T.gen.β b) (le : Z ≤ T.piece L.B L.w 0 u) (ht : T.Ht 0 Z H) (hu : 2⁻¹ ≤ u) :
    T.rk.gap (Z.map (Pairs.line A₀ A)) (G.V (L.P / G.θ ^ 2) 0 (u + 2 * G.θ)) ≤ 3 * H := by
  obtain ⟨b₀, b₁, b₂, b₃, -⟩ := widths G hb
  have pos := G.slight.pos
  have ker {N : I.Z} (h : N.size ≤ b) : N • Z ≤ T.piece L.B (L.w + L.P / G.θ ^ 2) 0 (u + G.θ) :=
    (Noise.smul_mono le).trans (T.smul_piece_le _ _ (by linarith) (by linarith))
  refine (T.rk.gap_mono ?_ le_rfl).trans ((T.rk.gap_sup_le _ _ _).trans (add_le_of_le_of_nonpos
    (G.vanishes ⟨by linarith, b₃⟩ ((Noise.smul_mono box).trans (smul_β_le (by linarith))) (ker size₀) (ht.smul A₀)
      (by linarith) (by linarith)) (T.rk.gap_of_le (G.piece_le (u := u + G.θ) _ _ (by linarith))).le))
  refine Noise.map_le_iff.2 fun x h => Noise.mem_sup.2 ⟨couple (A₀ • x) 0, ?_, couple 0 (Conj.lift (fun σ => A σ • .id _) x), ?_, by simp⟩
  · simpa using ⟨x, h, rfl⟩
  · simpa using fun σ => ker (size σ) (Noise.smul_mem_smul _ h)

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.residueTheorem : ResidueTheorem := by
  intro I X T ε S L G ⟨ε₁, ε₂⟩
  have E := L.toEfficient
  have pos := G.slight.pos; have hP := L.P_pos; have hℓ := L.ℓ_pos; have u₁ := L.le_u
  have ℓ₀ := inv_pos.2 hℓ
  have μ₀ := ℓ₀.trans_le L.le_μ; have ε₀ := ℓ₀.trans_le ε₁
  have err : (L.ℓ ^ 2)⁻¹ ≤ ε * L.μ := by rw [← inv_pow, sq]; gcongr; exact L.le_μ
  have small : 3 * G.θ < L.ℓ⁻¹ := ((Mild.ofNat 3).mul_slight G.slight).lt_inv L.mild_ℓ
  obtain ⟨b₀, b₁, b₂, b₃, -⟩ := widths G rfl
  have b₄ : L.P ^ 2 ≤ L.P ^ 4 := pow_le_pow_right₀ L.large_P.one_le (by norm_num)
  have b₅ : L.P ≤ L.ℓ * L.P := le_mul_of_one_le_left hP.le L.large_ℓ.one_le
  have b₆ : 2 * L.ℓ * L.P ≤ L.ℓ ^ 2 * L.P := by rw [sq]; gcongr; exact L.large_ℓ.ofNat_le 2
  have low : T.Ht 0 (T.piece L.B L.w 0 L.u ⊓ T.gen.β (2 * L.ℓ * L.P)) (2 * (ε * L.μ)) := by
    refine ((T.ht_piece _ _ _ _).inf (.β _)).mono ?_
    have h := T.height_le_corank L.B L.w 0 L.u
    rw [Marking.dvd_down] at h
    have : (1 - L.u) * T.corank L.B L.w 0 L.u ≤ ε * (2 * L.μ) :=
      mul_le_mul (by linarith) (L.corank_le.trans (by gcongr; linarith)) (T.corank_nonneg _ _ _ _) ε₀.le
    linarith [T.h1_nonneg L.B L.w L.u]
  obtain ⟨η, s, vector⟩ := exists_vector G E
  obtain ⟨_, ht⟩ := G.ht (L.P / G.θ ^ 2)
  refine ⟨η, _, s, L.mild_ℓ.pow 11, ?_⟩
  filter_upwards [vector, generates E (u := L.u) (by linarith),
    (Family.ae_iff _).2 ((typical_zero L.toMarkedPrimeParameters (ht 0 (L.u + 2 * G.θ))).pull Pairs.z .bot).same]
    with p vector ⟨N, hN, spans⟩ same split
  obtain ⟨A₀, A, ne, size₀, size, deep⟩ := vector split
  refine ⟨A₀, A, ne, size₀, size, fun γ σ => ?_⟩
  replace size₀ : A₀.size ≤ L.ℓ ^ 2 * L.P := by linarith [mul_le_of_le_one_left hP.le s.lt_one.le]
  have h₁ := (T.gap_map_hat_le p (some γ) (L.P / (L.ℓ ^ 11 * L.w)).log _ _ _).trans
    (gap_line G rfl size₀ (fun σ => size (σ * γ⁻¹)) (inf_le_right.trans (β_mono b₆)) inf_le_left low (by linarith))
  have h₂ := (Rank.gap_mono _ le_rfl (T.hat_mono (V_mono G le_rfl (u' := L.u + 2 * G.θ) (by linarith)))).trans (deep γ N hN)
  have h₃ := (Rank.gap_map_le _ _ _ (Pairs.line A₀ fun σ => A (σ * γ⁻¹))).trans (spans (some γ))
  rw [Noise.map_sup] at h₃
  have line := (Rank.gap_triangle _ _ _ _).trans (add_le_add h₃ ((Rank.gap_sup_le _ _ _ _).trans (add_le_add h₂ h₁)))
  replace line := (Rank.gap_sup_le _ _ _ _).trans (add_le_of_nonpos_of_le (Rank.gap_self _ _).le line)
  have unique := (T.rk.gap_mono le_rfl (T.piece_mono L.B 0 (t' := L.w + L.P ^ 4) (u' := L.u') (by linarith)
    (by linarith [L.u_add_le]))).trans (G.unique (t := L.P / G.θ ^ 2) (u := L.u + 2 * G.θ) 0 σ ⟨by linarith, le_rfl⟩
      ⟨by linarith, by linarith [L.u_add_le, L.u'_le]⟩ le_rfl)
  refine (Rank.gap_mono _ ?_ le_rfl).trans ((gap_unique (same _ _ (neg_logU_le_log _)) _ _ _).trans ((add_le_add line unique).trans ?_))
  · refine Noise.map_le_iff.2 fun x h => Noise.mem_map.2 ⟨A₀ • x - Pairs.line A₀ (fun σ => A (σ * γ⁻¹)) (Pairs.z x), ?_, by simp⟩
    refine Noise.mem_pull.2 ⟨sub_mem (Noise.mem_sup_left ?_) (Noise.mem_sup_right (Noise.app_mem_map _ ?_)), by simp⟩
    · exact T.smul_hat_le (G.smul_le 0 (by linarith) (by linarith)) (Noise.smul_mem_smul _ h)
    · have := T.hat_mono (G.le_prod _ _ _) h
      rw [T.hat_prod, T.hat_beta] at this
      exact (Noise.mem_prod.1 this).1
  · linarith [(G.slight.pow two_ne_zero).lt_inv (L.mild_ℓ.pow 2), mul_pos ε₀ μ₀]

end FiniteCoverTheory.DivisibilityMarkings.Residue
