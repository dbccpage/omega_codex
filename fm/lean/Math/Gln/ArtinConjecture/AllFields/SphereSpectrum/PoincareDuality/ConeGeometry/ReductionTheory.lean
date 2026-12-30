import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.ConeGeometry.AcyclicCarriers
import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.ConvexSupports
noncomputable section
open Filter Topology Set
open ArtinSoluble.Z.K (cob_cons map_cob cob_mem cob_congr cob_cob cob_sub cob_add cob_map cob_nil cob_zero)
open ArtinSoluble.L.Op.FiniteDomination hiding Ch dl ex bd mp sp
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃.ConeGeometry
open Ch Ch.PD
variable {K V : Type} [Field K] [CharZero K] {N : ℕ} [NormedAddCommGroup V] [NormedSpace ℝ V] {X B S : Set V} {ev : (Fin N → K) → V →ₗ[ℝ] ℝ}
  {Λ : Submodule ℤ (Fin N → K)} {Δ : Subgroup (GeneralLinearOver K N)} {ρ : Representation ℝ Δ V} {Q Q' : V} {a a' c : ℝ}

section
variable (X ev Λ ρ)

def sublevelSpan (Q : V) (a : ℝ) : CoordSubspace K N := .span K {x | x ∈ Λ ∧ ev x Q ≤ a}

def flag (Q : V) : Set (CoordSubspace K N) := sublevelSpan ev Λ Q '' Ioi 0

def semi : Set V := {Q | (∀ x, 0 ≤ ev x Q) ∧ ∃ a > 0, sublevelSpan ev Λ Q a ≠ ⊤}

structure Ctx : Prop where
  lat : IsLat Δ Λ
  isOpen : IsOpen X
  convex : Convex ℝ X
  ne : X.Nonempty
  stable : ∀ γ, ∀ Q ∈ X, ρ γ Q ∈ X
  ev_act : ∀ (γ : Δ) x Q, ev (γ.1.val.mulVec x) (ρ γ Q) = ev x Q
  nonneg : ∀ Q ∈ X, ∀ x, 0 ≤ ev x Q
  add_mem : ∀ c > (0 : ℝ), ∀ Q ∈ X, ∀ Q', (∀ x, 0 ≤ ev x Q') → c • Q + Q' ∈ X
  fin : ∀ Q ∈ X, ∀ R, {x | x ∈ Λ ∧ ev x Q ≤ R}.Finite
  pos : ∀ Q ∈ X, ⊥ ∈ flag ev Λ Q
  mahler : ∀ R, ∃ B ⊆ X, IsCompact B ∧ ∀ Q ∈ X, sublevelSpan ev Λ Q 1 = ⊥ → sublevelSpan ev Λ Q R = ⊤ → ∃ γ, ρ γ Q ∈ B
end

theorem sublevelSpan_le (h : ∀ x, ev x Q ≤ a → ev x Q' ≤ a') : sublevelSpan ev Λ Q a ≤ sublevelSpan ev Λ Q' a' := Submodule.span_mono fun x m => ⟨m.1, h x m.2⟩

theorem monotone_sw : Monotone (sublevelSpan ev Λ Q) := fun _ _ l => sublevelSpan_le fun _ k => k.trans l

theorem sublevelSpan_smul (p : 0 < c) : sublevelSpan ev Λ (c • Q) a = sublevelSpan ev Λ Q (a / c) := by simp only [sublevelSpan, map_smul, smul_eq_mul, le_div_iff₀' p]

theorem flag_chain : IsChain (· ≤ ·) (flag ev Λ Q) := monotone_sw.isChain_range.mono (image_subset_range _ _)

theorem span_eventually {W : Type} {l : Filter W} {S : Set (Fin N → K)} {f : W → CoordSubspace K N} (h : ∀ x ∈ S, ∀ᶠ w in l, x ∈ f w) :
    ∀ᶠ w in l, .span K S ≤ f w := by
  obtain ⟨E, u, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := K) S).1 (IsNoetherian.noetherian _)
  filter_upwards [E.eventually_all.2 fun x m => h x (u m)] with w k
  rwa [e, Submodule.span_le]

theorem convex_semi : Convex ℝ (semi ev Λ) := convex_iff_forall_pos.2 fun Q ⟨n, a, p, k⟩ Q' ⟨n', _⟩ u v u0 v0 _ =>
  ⟨fun x => by have := n x; have := n' x; simp only [map_add, map_smul]; positivity, u * a, by positivity,
    ne_top_of_le_ne_top k (sublevelSpan_le fun x l => by simp only [map_add, map_smul, smul_eq_mul] at l; nlinarith [mul_nonneg v0.le (n' x)])⟩

theorem ker_le (lat : IsLat Δ Λ) {F : CoordSubspace K N} (z : ∀ x ∈ F, ev x Q = 0) (p : 0 < a) : F ≤ sublevelSpan ev Λ Q a := fun x m => by
  obtain ⟨n, ne, l⟩ := lat.full x
  rw [← Submodule.smul_mem_iff _ (show (n : K) ≠ 0 from mod_cast ne), Nat.cast_smul_eq_nsmul]
  exact Submodule.subset_span ⟨l, (z _ (nsmul_mem m n)).trans_le p.le⟩

theorem zero_notMem (lat : IsLat Δ Λ) : 0 ∉ semi ev Λ := fun ⟨_, _, p, k⟩ => k (top_unique (ker_le lat (by simp) p))

theorem half (f : S.Finite) (u : S ⊆ semi ev Λ) (Q : V) : ∀ᶠ Q' in 𝓝[convexHull ℝ S] Q, ∀ x, ev x Q ≤ 2 * ev x Q' := by
  let := f.fintype
  have ct (i : S) : Continuous fun w : stdSimplex ℝ S => w.1 i := (continuous_apply i).comp continuous_subtype_val
  let φ (w : stdSimplex ℝ S) : V := ∑ i, w.1 i • i.1
  have c : Continuous φ := continuous_finsetSum _ fun i _ => (ct i).smul continuous_const
  refine eventually_nhdsWithin_iff.2 ((c.isClosedMap.eventually_nhds_fiber (p := fun w => ∀ x, ev x Q ≤ 2 * ev x (φ w)) Q ?_).mono fun Q' k m => ?_)
  · rintro w (rfl : φ w = Q)
    have (i : S) : ∀ᶠ v : stdSimplex ℝ S in 𝓝 w, w.1 i / 2 ≤ v.1 i := by
      obtain e | p := (w.2.1 i).eq_or_lt
      · exact .of_forall fun v => by linarith [v.2.1 i]
      · exact ((ct i).tendsto w).eventually_const_le (half_lt_self p)
    filter_upwards [eventually_all.2 this] with v k x
    simp only [φ, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [k i, (u i.2).1 x]
  · obtain ⟨w, w₀, w₁, e₀⟩ := (f.convexHull_eq (R := ℝ)).le m
    have s₁ : ∑ i : S, w i.1 = 1 := (Finset.sum_subtype f.toFinset (by simp) w).symm.trans w₁
    have e : φ ⟨fun i => w i.1, fun i => w₀ _ i.2, s₁⟩ = Q' := by
      rw [← e₀, Finset.centerMass_eq_of_sum_1 _ _ w₁]
      exact (Finset.sum_subtype f.toFinset (by simp) fun y => w y • y).symm
    simpa only [e] using k _ e

theorem Ctx.sublevelSpan_act (h : Ctx X ev Λ ρ) (γ : Δ) : sublevelSpan ev Λ (ρ γ Q) a = CoordSubspace.move γ.1 (sublevelSpan ev Λ Q a) := by
  refine Eq.trans (congrArg (Submodule.span K) (Subset.antisymm (fun x m => ?_) ?_)) (Submodule.map_span γ.1.val.mulVecLin _).symm
  · exact ⟨γ⁻¹.1.val.mulVec x, ⟨h.lat.stable _ γ⁻¹.2 _ m.1, by rw [← ρ.inv_self_apply γ Q, h.ev_act]; exact m.2⟩, by simp⟩
  · rintro _ ⟨x, m, rfl⟩
    exact ⟨h.lat.stable _ γ.2 _ m.1, (h.ev_act γ x Q).trans_le m.2⟩

theorem move_top {γ : GeneralLinearOver K N} {F} : CoordSubspace.move γ F = ⊤ ↔ F = ⊤ := Submodule.map_eq_top_iff (e := γ.toLin.toLinearEquiv)
theorem move_bot {γ : GeneralLinearOver K N} {F} : CoordSubspace.move γ F = ⊥ ↔ F = ⊥ := Submodule.map_eq_bot_iff (e := γ.toLin.toLinearEquiv)

theorem Ctx.flag_act (h : Ctx X ev Λ ρ) (γ : Δ) : flag ev Λ (ρ γ Q) = CoordSubspace.move γ.1 '' flag ev Λ Q := by
  simp only [flag, image_image, h.sublevelSpan_act]

theorem Ctx.semi_act (h : Ctx X ev Λ ρ) (γ : Δ) (m : Q ∈ semi ev Λ) : ρ γ Q ∈ semi ev Λ :=
  ⟨fun x => by rw [← h.ev_act γ⁻¹, ρ.inv_self_apply]; exact m.1 _, by simpa only [h.sublevelSpan_act, Ne, move_top] using m.2⟩

theorem Ctx.le_semi [NeZero N] (h : Ctx X ev Λ ρ) : X ⊆ semi ev Λ := fun Q m =>
  ⟨h.nonneg Q m, (h.pos Q m).imp fun _ k => ⟨k.1, k.2.trans_ne bot_ne_top⟩⟩

theorem Ctx.mem_of_mem_cone_of_ne_zero (h : Ctx X ev Λ ρ) (u : B ⊆ X) (m : Q ∈ cn B) (n : Q ≠ 0) : Q ∈ X := by
  obtain ⟨c, p, y, m, rfl⟩ := m
  simpa using h.add_mem c (p.lt_of_ne' (left_ne_zero_of_smul n)) y (u m) 0 (by simp)

variable [FiniteDimensional ℝ V]

theorem eventually_sw_le_of_lt (l : a < a') : ∀ᶠ Q' in 𝓝 Q, sublevelSpan ev Λ Q a ≤ sublevelSpan ev Λ Q' a' := span_eventually fun x m =>
  (((ev x).continuous_of_finiteDimensional.tendsto Q).eventually_le_const (m.2.trans_lt l)).mono fun _ k => Submodule.subset_span ⟨m.1, k⟩

variable (ev) in
theorem bound (cp : IsCompact B) (x) : ∃ R, ∀ Q ∈ B, ev x Q ≤ R :=
  (cp.image (ev x).continuous_of_finiteDimensional).bddAbove.imp fun _ k Q m => k ⟨Q, m, rfl⟩

variable (h : Ctx X ev Λ ρ)
include h

theorem Ctx.eventually_sw_eq_top_of_isCompact (cp : IsCompact B) : ∀ᶠ R in atTop, ∀ Q ∈ B, sublevelSpan ev Λ Q R = ⊤ := by
  refine (span_eventually (S := univ) (l := atTop) (f := fun R => ⨅ Q ∈ B, sublevelSpan ev Λ Q R) fun x _ => ?_).mono (by simp)
  obtain ⟨n, ne, l⟩ := h.lat.full x
  obtain ⟨R, k⟩ := bound ev cp (n • x)
  filter_upwards [eventually_ge_atTop R] with a le
  rw [← Submodule.smul_mem_iff _ (show (n : K) ≠ 0 from mod_cast ne), Nat.cast_smul_eq_nsmul]
  simp only [Submodule.mem_iInf]
  exact fun Q m => Submodule.subset_span ⟨l, (k Q m).trans le⟩

theorem Ctx.polytope (cp : IsCompact B) (u : B ⊆ X) : ∃ T : Finset V, B ⊆ interior (convexHull ℝ T) ∧ convexHull ℝ T ⊆ X := by
  obtain ⟨C, a, b, c, d⟩ := Loc.exists_convex h.isOpen h.convex cp u
  exact (b.exists_subset_interior_convexHull_finset_of_isCompact a (h.isOpen.mem_nhdsSet.2 d)).imp fun _ k => ⟨c.trans k.1, k.2⟩

theorem Ctx.short (cp : IsCompact B) (u : B ⊆ X) (R : ℝ) : {x | x ∈ Λ ∧ ∃ Q ∈ B, ev x Q ≤ R}.Finite := by
  obtain ⟨T, a, b⟩ := h.polytope cp u
  refine (T.finite_toSet.biUnion fun Q m => h.fin Q (b (subset_convexHull _ _ m)) R).subset fun x ⟨l, Q, m, k⟩ => ?_
  obtain ⟨y, i, j⟩ := ((ev x).concaveOn convex_univ).exists_le_of_mem_convexHull (subset_univ _) (interior_subset (a m))
  exact mem_biUnion i ⟨l, j.trans k⟩

theorem Ctx.finite (f : S.Finite) (s : S ⊆ semi ev Λ) (cp : IsCompact B) (u : B ⊆ X) : {γ | ∃ Q ∈ convexHull ℝ S, ρ γ Q ∈ cn B}.Finite := by
  have cS := f.isCompact_convexHull ℝ
  have : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ Q ∈ convexHull ℝ S, sublevelSpan ev Λ Q a ≠ ⊤ := by
    refine cS.induction_on (p := fun U => ∀ᶠ a in 𝓝 (0 : ℝ), ∀ Q ∈ U, sublevelSpan ev Λ Q a ≠ ⊤) (by simp) (fun _ _ u k => k.mono fun _ k Q m => k Q (u m))
      (fun _ _ a b => (a.and b).mono fun _ k Q m => m.elim (k.1 Q) (k.2 Q)) fun Q m => ⟨_, half f s Q, ?_⟩
    obtain ⟨a, p, k⟩ := (convexHull_min s convex_semi m).2
    filter_upwards [eventually_lt_nhds (half_pos p)] with b l Q' m
    exact ne_top_of_le_ne_top k (sublevelSpan_le fun x _ => by linarith [m x])
  obtain ⟨a, a0, low⟩ := this.exists_gt
  obtain ⟨R, R0, top⟩ := ((eventually_gt_atTop 0).and (h.eventually_sw_eq_top_of_isCompact cp)).exists
  choose n ne l using h.lat.full
  choose C hC using bound ev cS
  let e (i : Fin N) : Fin N → K := n (Pi.single i 1) • Pi.single i 1
  have inj : Function.Injective fun (γ : Δ) i => γ.1.val.mulVec (e i) := fun γ δ k => Subtype.ext (Units.ext (Matrix.ext_of_mulVec_single fun i => by
    have := congrFun k i
    simp only [e, Matrix.mulVec_smul] at this
    exact nsmul_right_injective (ne _) this))
  refine ((Finite.pi' fun i => h.short cp u (R * C (e i) / a)).preimage inj.injOn).subset ?_
  rintro γ ⟨Q, m, c, c0, y, b, k⟩ i
  refine ⟨h.lat.stable _ γ.2 _ (l _), y, b, (le_div_iff₀ a0).2 ?_⟩
  have lt : a < c * R := not_le.1 fun le => low Q m (by
    rw [← move_top (γ := γ.1), ← h.sublevelSpan_act, ← k]
    exact eq_top_mono (sublevelSpan_le fun x l => by rw [map_smul]; exact (mul_le_mul_of_nonneg_left l c0).trans le) (top y b))
  have := hC (e i) Q m
  rw [← h.ev_act γ, ← k, map_smul, smul_eq_mul] at this
  nlinarith [mul_le_mul_of_nonneg_left lt.le (h.nonneg y (u b) (γ.1.val.mulVec (e i))), mul_le_mul_of_nonneg_left this R0.le]

theorem Ctx.flags (cp : IsCompact B) (u : B ⊆ X) : (flag ev Λ '' cn B).Finite := by
  obtain ⟨R, top⟩ := (h.eventually_sw_eq_top_of_isCompact cp).exists
  refine (((h.short cp u R).finite_subsets.image (Submodule.span K)).insert ⊤).finite_subsets.subset ?_
  rintro _ ⟨_, ⟨c, c0, y, m, rfl⟩, rfl⟩ _ ⟨a, p, rfl⟩
  obtain rfl | c0 := c0.eq_or_lt
  · exact .inl (top_unique (ker_le h.lat (by simp) p))
  rw [sublevelSpan_smul c0]
  exact (le_total R (a / c)).imp (fun l => eq_top_mono (monotone_sw l) (top y m)) fun l =>
    ⟨{x | x ∈ Λ ∧ ev x y ≤ a / c}, fun x k => ⟨k.1, y, m, k.2.trans l⟩, rfl⟩

theorem Ctx.mahler' [NeZero N] (R : ℝ) : ∃ B ⊆ X, IsCompact B ∧ ∀ Q, (∀ x, 0 ≤ ev x Q) → sublevelSpan ev Λ Q 1 = ⊥ → sublevelSpan ev Λ Q R = ⊤ → ∃ γ, ρ γ Q ∈ B := by
  obtain ⟨B, u, cp, k⟩ := h.mahler (R + 1)
  obtain ⟨y, m⟩ := h.ne
  refine ⟨B, u, cp, fun Q n b t => ?_⟩
  have f := h.finite (S := {Q, (1 : ℝ) • y + Q}) (toFinite _) (pair_subset ⟨n, 1, one_pos, b.trans_ne bot_ne_top⟩ (h.le_semi (h.add_mem 1 one_pos y m Q n))) cp u
  have lim : Tendsto (fun c : ℝ => c • y + Q) (𝓝[>] 0) (𝓝 Q) := (Continuous.tendsto' (by fun_prop) 0 Q (by simp)).mono_left nhdsWithin_le_nhds
  refine (mem_iUnion₂.1 ((f.isClosed_biUnion fun γ _ => cp.isClosed.preimage (ρ γ).continuous_of_finiteDimensional).mem_of_tendsto lim ?_)).imp fun _ k => k.2
  filter_upwards [Ioo_mem_nhdsGT one_pos, lim.eventually (eventually_sw_le_of_lt (ev := ev) (Λ := Λ) (lt_add_one R))] with c p le
  obtain ⟨γ, i⟩ := k _ (h.add_mem c p.1 y m Q n) (eq_bot_mono (sublevelSpan_le fun x l => by
    rw [map_add, map_smul, smul_eq_mul] at l; linarith [mul_nonneg p.1.le (h.nonneg y m x)]) b) (eq_top_mono le t)
  refine mem_biUnion (x := γ) ⟨c • y + Q, ?_, 1, zero_le_one, _, i, one_smul _ _⟩ i
  rw [convexHull_pair]; exact ⟨1 - c, c, sub_nonneg.2 p.2.le, p.1.le, by ring, by module⟩

theorem Ctx.gap (m : Q ∈ semi ev Λ) : (∃ a > 0, sublevelSpan ev Λ Q a ≠ ⊥ ∧ sublevelSpan ev Λ Q a ≠ ⊤ ∧ sublevelSpan ev Λ Q a = sublevelSpan ev Λ Q (4 * a)) ∨
    ∃ a > 0, sublevelSpan ev Λ Q (4 * (4 ^ (N + 1) * a)) = ⊤ ∧ sublevelSpan ev Λ Q a = ⊥ := by
  obtain ⟨a, p, n⟩ := m.2
  obtain ⟨j, top⟩ := (((tendsto_pow_atTop_atTop_of_one_lt (r := (4 : ℝ)) (by norm_num)).atTop_mul_const p).eventually
    (h.eventually_sw_eq_top_of_isCompact (isCompact_singleton (x := Q)))).exists
  replace top := top Q rfl
  have mono := monotone_sw (ev := ev) (Λ := Λ) (Q := Q)
  generalize sublevelSpan ev Λ Q = f at *
  by_contra! k
  have grow (j : ℕ) (a : ℝ) (p : 0 < a) (b : f a ≠ ⊥) (t : f (4 ^ j * a) ≠ ⊤) : j ≤ Module.finrank K (f (4 ^ j * a)) := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [pow_succ', mul_assoc] at t ⊢
      have q : 0 < 4 ^ j * a := by positivity
      have le : f (4 ^ j * a) ≤ f (4 * (4 ^ j * a)) := mono (by linarith)
      have t := ne_top_of_le_ne_top t le
      exact (ih t).trans_lt (Submodule.finrank_lt_finrank_of_lt (le.lt_of_ne (k.1 _ q
        (ne_bot_of_le_ne_bot b (mono (le_mul_of_one_le_left p.le (one_le_pow₀ (by norm_num))))) t)))
  have step (a : ℝ) (p : 0 < a) (t : f (4 * a) = ⊤) : f a = ⊤ := by_contra fun n => by
    have e : 4 ^ (N + 1) * (a / 4 ^ (N + 1)) = a := by field_simp
    simpa using (grow (N + 1) (a / 4 ^ (N + 1)) (by positivity) (k.2 _ (by positivity) (by rwa [e])) (by rwa [e])).trans (Submodule.finrank_le _)
  induction j with
  | zero => exact n (by simpa using top)
  | succ j ih => exact ih (step _ (by positivity) (by rwa [pow_succ', mul_assoc] at top))

theorem Ctx.cover [NeZero N] : ∃ B ⊆ X, IsCompact B ∧ ∀ S ⊆ semi ev Λ, S.Finite → ∀ Q ∈ convexHull ℝ S,
    (∃ F, F ≠ ⊥ ∧ F ≠ ⊤ ∧ ∀ᶠ Q' in 𝓝[convexHull ℝ S] Q, F ∈ flag ev Λ Q') ∨ ∃ γ, ∀ᶠ Q' in 𝓝 Q, ρ γ Q' ∈ cn B := by
  obtain ⟨B, u, cp, k⟩ := h.mahler' (4 * 4 ^ (N + 1))
  obtain ⟨T, i, j⟩ := h.polytope cp u
  refine ⟨_, j, T.finite_toSet.isCompact_convexHull ℝ, fun S s f Q m => ?_⟩
  have m := convexHull_min s convex_semi m
  refine (h.gap m).imp (fun ⟨a, p, b, t, e⟩ => ⟨_, b, t, ?_⟩) fun ⟨a, p, t, b⟩ => ?_
  · filter_upwards [half f s Q, nhdsWithin_le_nhds (eventually_sw_le_of_lt (ev := ev) (Λ := Λ) (show a < 2 * a by linarith))] with Q' u v
    exact ⟨2 * a, mul_pos two_pos p, le_antisymm ((sublevelSpan_le fun x _ => by linarith [u x]).trans e.ge) v⟩
  obtain ⟨γ, m⟩ := k (a⁻¹ • Q) (fun x => by have := m.1 x; rw [map_smul]; positivity) (by simpa [sublevelSpan_smul (inv_pos.2 p)])
    (by simpa [sublevelSpan_smul (inv_pos.2 p), mul_assoc])
  exact ⟨γ, ((((ρ γ).continuous_of_finiteDimensional.comp (continuous_const_smul a⁻¹)).tendsto Q).eventually_mem
    (mem_interior_iff_mem_nhds.1 (i m))).mono fun Q' m => ⟨a, p.le, _, m, by simp [p.ne']⟩⟩

end ArtinAllFields.SphereSpectrum.PoincareDuality₃.ConeGeometry
