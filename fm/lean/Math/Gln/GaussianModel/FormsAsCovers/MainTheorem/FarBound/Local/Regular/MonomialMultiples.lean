import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Regular.SystemComparison

noncomputable section

namespace FormsAsCovers.Summit.Far.Regular.Terms

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal.Seeds Model

variable {P ι K : Type} [Divisors P] {d : ℕ} {X : Model P d} [OpField K] [Consts K X.F] {T : Terms} {D E H Z : P → ℝ} {δ ε r s c w : ℝ} {t b t' b' : ℚ}

theorem exists_shrink (d : ℕ) (lt : r < s) : ∃ θ : ℚ, 0 < θ ∧ θ < 1 ∧ r < θ ^ d * s :=
  have lim := (show Continuous fun θ : ℚ => (θ : ℝ) ^ d * s from (Rat.continuous_coe_real.pow d).mul_const s).tendsto' 1 s (by simp)
  let ⟨θ, m, h⟩ := Filter.nonempty_of_mem (inter_mem (Ioo_mem_nhdsLT one_pos) (nhdsWithin_le_nhds (lim.eventually_const_lt lt))); ⟨θ, m.1, m.2, h⟩

theorem Row.under {M M' : T.I → Set X.F} {W} (h : T.Row K M δ r (D + E)) (w : ∀ ε > 0, X.IsSystem ε E W) (k : ∀ᶠ q in T.l, Under K 0 (M' q) (tens W (M q))) :
    T.Row K M' δ r D := ((systems_tens tendsto_id (tendsto_systems.2 fun ε p => .of_forall fun _ => w ε p)).eventually h).mono fun V h =>
  (h.and k).mono fun _ h => h.1.of ((h.2.tens_left V).left (.assoc ..))

variable (T H Z) in
structure Family (M : ℚ → ℚ → T.I → Set X.F) : Prop where
  big : X.IsBig H
  convex : IsConvex Z
  nonneg : 0 ≤ Z
  tendsto {t b : ℚ} : 0 < t → 0 < b → Tendsto (M t b) T.l (X.systems ((t : ℝ) • H + (b : ℝ) • Z))
  one : T.IsFinite X.k (M 1 1)
  moves (t b : ℚ) {t' b' : ℚ} : 0 ≤ t' → 0 ≤ b' → T.Moves (M t b) (M (t' + t) (b' + b)) ((t' : ℝ) • H + (b' : ℝ) • Z)
  under {t b t' b' : ℚ} : 0 < t → 0 < b → 0 < t' → 0 < b' → ∃ D W, IsConvex D ∧ (∀ ε > 0, X.IsSystem ε D W) ∧ ∀ᶠ q in T.l, Under X.k 0 (M t' b' q) (tens W (M t b q))

namespace Family

variable {M : ℚ → ℚ → T.I → Set X.F}

def density (_ : T.Family H Z M) : ℝ := sInf {c | 0 < c ∧ T.Small (M 1 1) c}

variable (h : T.Family H Z M) (p : 0 < t) (q : 0 < b)

theorem density_nonneg : 0 ≤ h.density := Real.sInf_nonneg fun _ h => h.1.le

include h p q

theorem isBig : X.IsBig ((t : ℝ) • H + (b : ℝ) • Z) :=
  have ⟨c, z, v⟩ := h.big.smul (Rat.cast_pos.2 p); have e := Divisors.smul_mem (Rat.cast_pos.2 q).le h.convex
  ⟨Divisors.add_mem c e, add_nonneg z (smul_nonneg (Rat.cast_pos.2 q).le h.nonneg), v.trans_le (by rw [add_comm]; exact vol_le_add c e)⟩

theorem finite : T.IsFinite X.k (M t b) := fun _ c => let ⟨_, _, e, w, k⟩ := h.under one_pos one_pos p q
  (h.one (Divisors.add_mem c e)).imp fun _ h δ p => (h δ p).under w k

theorem small (p' : 0 < t') (q' : 0 < b') : T.Small (M t b) c → T.Small (M t' b') c := fun ⟨_, u, l⟩ => let ⟨_, _, e, w, k⟩ := h.under p q p' q'
  ⟨_, Divisors.add_mem e u, fun _ c => rank_le fun _ lt _ z =>
    ((h.finite p q).row (Divisors.add_mem c e) ((l (Divisors.add_mem c e)).trans_lt (by rwa [add_assoc])) z).under w k⟩

theorem le_image [Fintype ι] {a : ι → _} {D : ι → _} {Q : ι → _} (near : ∀ j, X.Near (D j) (Q j)) (r0 : 0 ≤ r) (w0 : 0 ≤ w)
    (spans : ∀ ⦃U R⦄, X.Near U R → ∀ ρ > 0, ρ < w * ∑ j, X.vol (D j + U) → Spans a (Q · + R) ρ) (k : ∀ δ > 0, T.Image X.k (M t b) a δ r D) :
    h.density * (w * ∑ j, X.vol (D j + ((t : ℝ) • H + (b : ℝ) • Z))) ≤ r := not_lt.1 fun lt => by
  obtain ⟨θ, θ0, θ1, lt⟩ := exists_shrink d lt
  have z := h.density_nonneg; have p' := mul_pos (sub_pos.2 θ1) p; have q' := mul_pos (sub_pos.2 θ1) q
  have moves := h.moves ((1 - θ) * t) ((1 - θ) * b) (mul_pos θ0 p).le (mul_pos θ0 q).le
  simp only [← add_mul, add_sub_cancel, one_mul] at moves
  replace lt : r < h.density * (w * ∑ j, X.vol (D j + (((θ * t : ℚ) : ℝ) • H + ((θ * b : ℚ) : ℝ) • Z))) := lt.trans_le <| by
    rw [mul_left_comm, mul_left_comm _ w, Finset.mul_sum]; gcongr with j
    exact vol_shrink (near j).1 (h.isBig p q).1 (h.isBig (mul_pos θ0 p) (mul_pos θ0 q)).1 (mod_cast θ0.le) (mod_cast θ1.le) (le_of_eq (by push_cast; module))
  replace z := z.lt_of_ne' (left_ne_zero_of_mul (r0.trans_lt lt).ne')
  obtain ⟨ρ, l, lt⟩ := exists_between ((div_lt_iff₀' z).2 lt)
  have ρ0 : 0 < ρ := l.trans_le' (by positivity)
  obtain ⟨c, l, low⟩ := exists_between ((div_lt_comm₀ z ρ0).1 l)
  have c0 : 0 < c := l.trans_le' (by positivity)
  exact low.not_ge (csInf_le ⟨0, fun _ h => h.1.le⟩ ⟨c0, h.small p' q' one_pos one_pos <|
    moves.small (h.tendsto p' q' (systems_finite _)) near (fun R k => spans k ρ ρ0 lt) k c0 ρ0 ((div_lt_iff₀ ρ0).1 l)⟩)

theorem rank_eq (cv : IsConvex D) : T.rank X.k (M t b) D = h.density * X.vol (D + ((t : ℝ) • H + (b : ℝ) • Z)) := by
  have ⟨e, _, pos⟩ := h.isBig p q
  replace pos := pos.trans_le (vol_le_add e cv)
  refine le_antisymm ((div_le_iff₀ pos).1 (le_csInf ?_ fun c k => (div_le_iff₀ pos).2 <|
    (h.small one_pos one_pos p q k.2).rank_le (h.finite p q) (h.tendsto p q) e cv k.1)) (le_of_forall_gt_imp_ge_of_dense fun r l => ?_)
  · obtain ⟨⟨r, row⟩, Q, near⟩ := And.intro (h.one h.big.1) (X.exists_near h.big.1)
    obtain ⟨c, c0, lt⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.atTop_mul_const (half_pos h.big.3)).eventually_gt_atTop r)).exists
    exact ⟨c, c0, Moves.refl.small (h.tendsto one_pos one_pos (systems_finite _)) (fun _ : Unit => near)
      (fun _ k => spans_one (near.add k) (half_pos h.big.3) (by simpa using h.big.3)) (fun δ z => (row δ z).image) c0 (half_pos h.big.3) lt⟩
  obtain ⟨Q, near⟩ := X.exists_near cv
  simpa using h.le_image p q (fun _ : Unit => near) (rank_nonneg.trans l.le) zero_le_one (fun _ _ k _ z l => spans_one (near.add k) z (by simpa using l))
    fun _ z => ((h.finite p q).row cv l z).image

omit q

theorem exists_le_row (lt : c < h.density) :
    ∃ η > 0, ∀ ⦃b D r⦄, 1 ≤ b → IsConvex D → T.Row X.k (M t b) η r D → c * X.vol (D + ((t : ℝ) • H + (b : ℝ) • Z)) ≤ r := by
  obtain neg | c0 := le_or_gt c 0
  · exact ⟨1, one_pos, fun _ _ _ l cv k => (mul_nonpos_of_nonpos_of_nonneg neg (Free.vol_nonneg X (Divisors.add_mem cv (h.isBig p (by linarith)).1))).trans k.nonneg⟩
  obtain ⟨θ, θ0, θ1, lt⟩ := exists_shrink d lt
  have q := sub_pos.2 θ1; have p' := mul_pos q p; have zero := (Near.zero (X := X)).1
  obtain ⟨η, η0, k⟩ := exists_uniform (c := c / θ ^ d) (h.tendsto p' q) (h.isBig p' q).1 zero (by positivity) <| by
    rw [h.rank_eq p' q zero, zero_add]; exact mul_lt_mul_of_pos_right ((div_lt_iff₀' (by positivity)).2 lt) (h.isBig p' q).3
  refine ⟨η, η0, fun b D r l cv row => le_trans ?_ (k (h.moves _ _ (b' := b - (1 - θ)) (mul_pos θ0 p).le (by linarith)) cv (by simpa [← add_mul] using row))⟩
  refine le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_left (vol_shrink (r := θ) cv (h.isBig p (one_pos.trans_le l)).1 (h.isBig (mul_pos θ0 p) (by linarith)).1
    (mod_cast θ0.le) (mod_cast θ1.le) ?_) (by positivity))
  rw [smul_add, smul_smul, smul_smul, Rat.cast_mul]
  exact add_le_add_right (smul_le_smul_of_nonneg_right (by norm_cast; nlinarith) h.nonneg) _

theorem integrable (ε0 : 0 < ε) : ∃ δ > 0, ∀ ⦃b D⦄, 1 ≤ b → IsConvex D → ∀ η > 0, ∀ᶠ V in X.systems D, ∀ᶠ q in T.l, ∀ ⦃r⦄ ⦃N : Set X.F⦄, N.Finite → N ⊆ Submodule.span X.kᵐᵒᵖ V →
    HasFewFunctions X.k δ r (tens N (M t b q)) → HasFewFunctions X.k η (r + ε * X.vol (D + ((t : ℝ) • H + (b : ℝ) • Z)) * T.κ q) (tens N (M t b q)) := by
  obtain ⟨δ, δ0, k⟩ := h.exists_le_row p (c := h.density - ε / 3) (by linarith)
  refine ⟨_, half_pos δ0, fun b D l cv η η0 => ?_⟩
  have q := one_pos.trans_le l; have eq := h.rank_eq p q cv
  have pos := mul_pos ε0 ((h.isBig p q).3.trans_le (vol_le_add (h.isBig p q).1 cv))
  replace k := fun r => @k b D r l cv
  generalize X.vol _ = v at eq pos k
  obtain ⟨θ, θ0, up⟩ := (hasBasis_systems D).eventually_iff.1 ((h.finite p q).row (r := (h.density + ε / 2) * v) cv (by linarith) (lt_min η0 (half_pos δ0)))
  obtain ⟨W, low, w⟩ := ((not_row (mt (k ((h.density - ε / 2) * v)) (by linarith))).and_eventually (eventually_isSystem D (half_pos θ0))).exists
  refine (eventually_isSystem D (half_pos θ0)).mono fun V s => (low.and ((up ((s.union w).mono (add_halves θ).le)).and
    (h.tendsto p q (systems_finite _)))).mono fun q k r N f sub few => ?_
  exact (few_part_of_not_few_whole (finite_tens (f.union w.1) k.2.2) (tens_mono subset_union_left le_rfl) (k.2.1.of ((Under.of_span (union_subset
    (sub.trans (Submodule.span_mono subset_union_left)) (subset_union_right.trans Submodule.subset_span))).tens_right _))
    (mt (fun h => (h.of (.of_subset (tens_mono subset_union_right le_rfl))).weaken (by grind) le_rfl) k.1) few).weaken (min_le_left ..) (by linarith)

end FormsAsCovers.Summit.Far.Regular.Terms.Family
