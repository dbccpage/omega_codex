import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.RingTranslation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.ApproximateSectionCommutation

noncomputable section

namespace FormsAsCovers.Summit.Far.Tame

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set _root_.FormsAsCovers.Summit.Near
open GaussianFoundations.TestsBoundedBy (spare)
open Submodule (span)
open Free (κ pad vec FreeAmbientModule rows)

local notation "I" => ℕ × ℕ × ℕ

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {n : Deg H → ℕ} {R : Matrices Y.all 𝕋.base.C n}
  {a b h u o : Deg H} {r η ρ : ℝ} {pos : 0 < r} {σ : I → Y.Fn} {U : P → ℝ}

local instance (Q q) : Fintype (pad Y Q q) := (Free.finite_pad ..).fintype

structure Terms (σ : I → Y.Fn) (U : P → ℝ) (g : Deg H) where
  Q : ∀ n, Val (X.E n) → ℝ
  y : I → Y.Fn
  β (q : I) : pad Y Q q → Y.Ring
  near : X.Near U Q
  null : Tendsto (‖y ·‖) tripleUltrafilter (𝓝 0)
  spec (q a) : β q a ∈ Y.all.sec g ∧ Lies (range TestsBoundedBy.odd) (β q a) ∧ od (y q) ∣ od (σ q) * od a.1 - Y.fn (β q a)

namespace Terms
variable (T : Terms σ U (b - h))

abbrev col (t : Seed R h pos) (q a) := R.act h b (T.β q a) *ᵥ t.ξ q

theorem exists_seed {m} {v : Fin m → Fin (n h) → _} (f : FillsBy R v b ρ η) (unit : IsUnit (mk₃ σ)) (pos : 0 < r) (vol : 0 < X.vol U) {ε : ℝ} (p : 0 < ε)
    (l : Mx.rk (R.act b b 1) < r * X.vol U * ρ) : ∃ t : Seed R h pos, ∀ᶠ q in tripleUltrafilter, Mx.rk (R.act b b 1) ≤ extent (T.col t q) + ε + η := by
  have κ0 q : (0 : ℝ) < κ 𝕋.base pos q := mod_cast Free.κ_pos _ pos q
  obtain ⟨ρ', l, lt⟩ := exists_between ((div_lt_iff₀' (mul_pos pos vol)).2 l)
  choose y c big le using fun q => Free.exists_generator (𝕋.change.hom <| Y.fn <| T.β q ·) (fun a j => R.act h b (T.β q a) *ᵥ v j) (Free.κ_pos 𝕋.base pos q) (r := ρ')
    (mul_pos (κ0 q) (mul_pos pos vol)) (ENNReal.ofReal_pos.2 p).ne' (fun a _ => mem_row R (T.spec q a).1 _) <| by
      rw [← ofReal_rk, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (κ0 q).le, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg (κ0 q).le (Mx.rk_nonneg _)), mul_assoc]
      exact mul_lt_mul_of_pos_left ((div_lt_iff₀' (mul_pos pos vol)).1 l) (κ0 q)
  refine ⟨⟨fun q => Free.comb v fun j => od (y q j * corner _ (κ 𝕋.base pos q)), fun q c => ?_, fun q => ?_⟩, ?_⟩
  · have e j : Mx.lin (R.act h h (Y.const c)) (v j) = _ := f.1 j c
    change Mx.lin (R.act h h _) _ = _
    simp only [Free.comb_apply, map_sum, map_smul, e, Finset.smul_sum, smul_smul, (commute_evenEmbedding_oddEmbedding ..).op.eq]
  · simp only [Free.comb_apply, Finset.smul_sum, smul_smul, ← op_mul, ← map_mul, mul_assoc, corner_spec.1]
  have t := (Free.isStable_odd_image₂ 𝕋.base pos T.near _ (mul_pos pos vol)).sub (((tendsto_mk₃ σ).const_sub 1).add T.null)
  rw [div_self (by positivity), min_self, isUnit_iff_rank.1 unit] at t
  filter_upwards [t.eventually_const_le (u := 1 + ρ' - ρ) (by linarith)] with q t
  have k := Free.excess_le_of_dvd (K := 𝕋.base.C) (fun a => by simpa only [map_sub, map_mul, map_oddEmbedding] using map_dvd 𝕋.change.hom (T.spec q a).2.2) (κ 𝕋.base pos q * (r * X.vol U))
    (a := fun a : pad Y T.Q q => od (𝕋.change.hom a)) (β := (𝕋.change.hom <| Y.fn <| T.β q ·)) (σ := od (𝕋.change.hom (σ q))) (y := od (𝕋.change.hom (T.y q)))
  rw [norm_hom od, norm_hom od, OpHom.rank_map, OpHom.rank_map] at k
  rw [𝕋.pad_eq, image_image, image_eq_range] at t
  refine (f.2 (T.β q) (c q) (T.spec q · |>.1) (by linarith! [big q])).trans ((add_le_add (ENNReal.toReal_le_add (le q) (Rk.ne_top _ _) (by simp)) le_rfl).trans ?_)
  rw [ENNReal.toReal_ofReal p.le]
  refine le_of_eq (congrArg (extent · + ε + η) (funext fun a => ?_))
  change _ = Mx.lin (R.act h b _) _
  simp only [Free.comb_apply, map_sum, map_smul]; rfl

variable {t : Seed R h pos} (fresh : ∀ q a, t.Fresh q b (T.β q a))
include fresh

theorem comb_mem (k : ∀ q, pad Y T.Q q → 𝕋.base.C) :
    (vec _ pos fun q => Free.comb (fun a : pad Y T.Q q => ev (od (𝕋.change.hom a))) (k q), fun i => lim fun q => Free.comb (T.col t q) (k q) i) ∈ t.rel σ b := by
  refine ⟨U, T.Q, _, T.near, fun q => (EvenSiteBaseChange.span_pad T.Q q).ge ⟨k q, rfl⟩, rfl, _,
    fun q => sum_mem (t := .univ) fun a _ => Submodule.smul_mem _ (op (k q a)) (Submodule.subset_span ⟨⟨_, (T.spec q a).1⟩, fresh q a, rfl⟩),
    fun ε p => (T.null.eventually_le_const p).mono fun q l => ⟨_, l, ?_⟩, by simp only [Prod.snd_sum]; rfl⟩
  simp only [Prod.fst_sum, Free.comb_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun a _ => ?_
  simpa only [map_sub, map_mul, map_oddEmbedding, sub_mul, mul_assoc] using! (map_dvd ev (map_dvd 𝕋.change.hom (T.spec q a).2.2)).mul_right (emb _ _ (k q a))

theorem total (v) (m : v ∈ rows 𝕋.base pos U) : ∃ w, (v, w) ∈ t.rel σ b := by
  obtain ⟨z, i, rfl⟩ := (Free.rows_eq T.near).le m
  choose k e using fun q => (EvenSiteBaseChange.span_pad (𝕋 := 𝕋) T.Q q).le (i q)
  obtain rfl : _ = z := funext e
  exact ⟨_, T.comb_mem fresh k⟩

theorem large {x} (l : ∀ᶠ q in tripleUltrafilter, x ≤ extent (T.col t q)) : ∃ w : Fin (n b) → _, x ≤ extent w ∧ ∀ j, ∃ v ∈ rows 𝕋.base pos U, (v, w j) ∈ t.rel σ b := by
  choose W img using fun q => Mx.exists_eq_img (Submodule.fg_span (R := 𝕋.base.Cᵐᵒᵖ) (finite_range (T.col t q)))
  refine ⟨fun j i => limitMatrix₂ W i j, extent_eq (fun j i => limitMatrix₂ W i j) ▸ ge_of_tendsto (tendsto_rank_limitMatrix W) (l.mono fun q l => by rwa [extent, img] at l), fun j => ?_⟩
  choose k e using fun q => (Free.range_comb _).ge ((img q).ge ⟨Pi.single j 1, mulVec_single_one (W q) j⟩)
  exact ⟨_, (Free.rows_eq T.near).ge ⟨_, fun q => (EvenSiteBaseChange.span_pad T.Q q).ge ⟨k q, rfl⟩, rfl⟩, by simpa only [e] using! T.comb_mem fresh k⟩

end Terms

variable (R pos h u o) in
structure Maps (𝒞 : Set (Deg H)) (η : ℝ) where
  t : Seed R h pos
  σ : I → Y.Fn
  φ (c : Deg H) : rows 𝕋.base pos ↑(c + u) →ₗ[𝕋.base.flat.Cᵐᵒᵖ] Fin (n (c + o)) → 𝕋.base.flat.C
  mem {c : Deg H} : c ∈ 𝒞 → ∀ v, (v.1, φ c v) ∈ t.rel σ (c + o)
  large : ∃ w : Fin (n (0 + o)) → _, Mx.rk (R.act (0 + o) (0 + o) 1) - η ≤ extent w ∧ ∀ j, ∃ v ∈ rows 𝕋.base pos ↑(0 + u), (v, w j) ∈ t.rel σ (0 + o)

theorem exists_maps (big : X.IsBig H) (wide : ∃ δ > (0 : ℝ), δ • H.1 ≤ u) (vol : 0 < X.vol u) (e : h + u + u = o) {𝒞 : Set (Deg H)} (fin : 𝒞.Finite) (zero : 0 ∈ 𝒞)
    (convex : ∀ c ∈ 𝒞, IsConvex (c + u).1) {m} {v : Fin m → Fin (n h) → _} (f : FillsBy R v o ρ η) (pos : 0 < r) (p : 0 < η) (l : Mx.rk (R.act o o 1) < r * X.vol u * ρ) :
    ∃ g : 𝔖, Nonempty (Maps (moved R g⁻¹.toEmbedding (spare g)) h u o pos 𝒞 (2 * η)) := by
  have := clearing_neBot (Y := Y) big; have := fin.to_subtype
  obtain ⟨σ, unit, clears⟩ := ((eventually_unit (Y := Y) H).and (eventually_all.2 fun c : 𝒞 => eventually_clears H (convex c c.2))).exists
  have T (c : 𝒞) : Terms σ ↑(c.1 + u) (c.1 + o - h) := Nonempty.some <|
    let ⟨Q, y, β, a, b, k⟩ := (clears c).exists_terms big (v := c.1 + o - h) (wide.imp fun _ => .imp_right fun l => (add_le_add le_rfl l).trans_eq (by simp [← e]; abel))
    ⟨Q, y, β, a, b, k⟩
  rw [← zero_add o] at f l
  obtain ⟨t, large⟩ := (T ⟨0, zero⟩).exists_seed f unit pos (by rwa [zero_add]) p (by rwa [zero_add u])
  let β (x : Σ c q, pad Y (T c).Q q) := (T x.1).β x.2.1 x.2.2
  obtain ⟨A, odd, count, fix⟩ : Lies (range TestsBoundedBy.odd) β := lies_pi.2 fun x => ((T _).spec _ _).2.1
  obtain ⟨g, stay, off⟩ := exists_off (fun x : Σ c : 𝒞, (Σ q, pad Y (T c).Q q) × Fin (n (c.1 + o)) => (T x.1).col t _ x.2.1.2 x.2.2) count odd
  let s : Seed (moved R g⁻¹.toEmbedding (spare g)) h pos := ⟨(spare g • t.ξ ·), fun q => (t.odd q).moved (spare_undo g), fun q => funext fun i => by
    simpa [spare_fix (lies_range_odd_oddEmbedding _)] using congrArg (spare g • · i) (t.small q)⟩
  have col c q : (T c).col s q = (spare g • (T c).col t q ·) := funext fun a => (moved_mulVec ..).trans <| congrArg (fun s => spare g • (R.act h (c.1 + o) s *ᵥ t.ξ q)) <|
    .trans (funext fun _ => move_eq _ (Nominal.lies _) (g := g⁻¹) fun _ _ => rfl) (congrFun (fix g⁻¹ fun s m => g.symm_apply_eq.2 (stay s m).symm) ⟨c, q, a⟩)
  have fresh c q a : s.Fresh q (c.1 + o) ((T c).β q a) := ⟨((T c).spec q a).2.1, fun k i => (congrArg _ (congrFun₂ (col c q) a i)).mpr <|
    (((lies_move TestsBoundedBy.even (lies_ev k)).mono (range_comp _ _).ge).apart (off.apply ⟨c, ⟨q, a⟩, i⟩) disjoint_compl_right).commute⟩
  have this (c : Deg H) : IsLat 𝕋.base.flat.C (rows 𝕋.base pos c) := Free.isPlain.space c
  have all c (m : c ∈ 𝒞) : ∃ φ : rows 𝕋.base pos ↑(c + u) →ₗ[𝕋.base.flat.Cᵐᵒᵖ] _, ∀ v, (v.1, φ v) ∈ s.rel σ (c + o) := Seed.exists_map ((T ⟨c, m⟩).total (fresh _))
  choose! φ mem using all
  exact ⟨g, s, σ, φ, mem _, (T ⟨0, zero⟩).large (fresh _) (large.mono fun q l => by rw [col, extent_copy, rk_moved]; linarith!)⟩

end FormsAsCovers.Summit.Far.Tame
