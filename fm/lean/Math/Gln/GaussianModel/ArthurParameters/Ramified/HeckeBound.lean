import Gln.GaussianModel.ArthurParameters.Ramified.CouplingGaps
import Gln.GaussianModel.ArthurParameters.Ramified.TemperedCoupling

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Ramified
open Cartan Chevalley NumberField Filter Module
open Soergel (exists_isKazhdanLusztigElement classOf)
open Change (disc)
open GaussianFoundations.Ideles (Place)
open scoped InnerProductSpace
variable {ι ι₁ ι₂ n V W : Type} [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype n] [DecidableEq n] {C : Cartan ι}
  {C₁ : Cartan ι₁} {C₂ : Cartan ι₂} {G : Chevalley C n} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (B : C.Node → End ℂ V) {S : Set V} {d : ℕ} {x : V} {f : LaurentPolynomial ℤ →+* ℂ} {Φ : C.AffWeyl → End ℂ V}

def reach (S : Set V) : Submodule ℂ V := .span ℂ {x | ∃ u : List C.Node, ∃ f ∈ S, (u.map B).prod f = x}

def Reached (d : ℕ) (x : V) : Prop := ∃ S : Set V, (∀ f ∈ S, ∀ i, B (.inl i) f = 0) ∧ Module.rank ℂ (reach B S) ≤ d ∧ x ∈ reach B S

variable {B}

theorem reach_le {U : Submodule ℂ V} (le : S ⊆ U) (h : ∀ s, ∀ x ∈ U, B s x ∈ U) : reach B S ≤ U :=
  Submodule.span_le.2 fun _ ⟨u, _, m, e⟩ => e ▸ u.rec (le m) fun s _ => h s _

theorem step_reach (s) : reach B S ≤ (reach B S).comap (B s) := Submodule.span_le.2 fun _ ⟨u, f, m, e⟩ => Submodule.subset_span ⟨s :: u, f, m, e ▸ rfl⟩

theorem kl_reach (w) (m : x ∈ reach B S) : kl B w x ∈ reach B S :=
  Set.mem_of_eq_of_mem (s := (reach B S : Set V)) (map_comb (B := fun s => (B s).restrict (step_reach s)) (reach B S).subtype (fun _ _ => rfl) _ ⟨x, m⟩).symm (Subtype.prop _)

theorem reach_le_short (z : ∀ f ∈ S, ∀ i, B (.inl i) f = 0) (le : Module.rank ℂ (reach B S) ≤ d) : reach B S ≤ short B d := by
  have := rank_lt_aleph0_iff.1 (le.trans_lt Cardinal.natCast_lt_aleph0)
  by_contra no
  have grows (k) (l : k ≤ d) : reach B S ⊓ short B k < reach B S ⊓ short B (k + 1) := (inf_le_inf_left _ (short_mono k.le_succ)).lt_of_not_ge fun h =>
    no ((reach_le (U := reach B S ⊓ short B k) (fun f m => ⟨Submodule.subset_span ⟨[], f, m, rfl⟩, mem_short (z f m)⟩)
      fun s _ m => h ⟨step_reach s m.1, step_mem s m.2⟩).trans (inf_le_right.trans (short_mono l)))
  have count (k) (l : k ≤ d + 1) : k ≤ finrank ℂ (reach B S ⊓ short B k :) := by
    induction k with
    | zero => omega
    | succ k ih => exact (ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt (grows k (by omega)))
  exact d.not_succ_le_self ((count _ le_rfl).trans ((Submodule.finrank_mono inf_le_left).trans (finrank_le_of_rank_le le)))

theorem Reached.norm_le (r : Reached B d x) (h : IsHecke f B Φ) (symm : ∀ s x y, ⟪x, B s y⟫_ℂ = ⟪B s x, y⟫_ℂ) {w M} (pos : 0 ≤ M) (le : ∀ b, Couples B w⁻¹ d b → b ≤ M ^ 2) :
    ‖kl B w x‖ ≤ M * ‖x‖ := by
  obtain ⟨S, z, dim, m⟩ := r
  have := rank_lt_aleph0_iff.1 (dim.trans_lt Cardinal.natCast_lt_aleph0)
  let T : End ℂ (reach B S) := (kl B w⁻¹ * kl B w).restrict fun _ m => kl_reach _ (kl_reach _ m)
  have val (x y) : ⟪x, T y⟫_ℂ = ⟪kl B w x, kl B w y⟫_ℂ := (inner_kl h symm ..).trans (by rw [inv_inv]; rfl)
  have s : T.IsSymmetric := fun x y => by rw [← inner_conj_symm, val, val, inner_conj_symm]
  have := congr(RCLike.re $(((s.eigenvectorBasis rfl).repr.inner_map_map ⟨x, m⟩ _).trans (val _ ⟨x, m⟩)))
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), ← inner_self_eq_norm_sq (𝕜 := ℂ), ← this, mul_pow, show ‖x‖ = _ from ((s.eigenvectorBasis rfl).repr.norm_map ⟨x, m⟩).symm,
    EuclideanSpace.norm_sq_eq, PiLp.inner_apply, map_sum, Finset.mul_sum]
  gcongr with i
  rw [s.eigenvectorBasis_apply_self_apply, ← smul_eq_mul, inner_smul_right, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
  gcongr
  exact le _ ⟨_, reach_le_short z dim (s.eigenvectorBasis rfl i).2, by simpa using (s.eigenvectorBasis rfl).orthonormal.ne_zero i,
    by rw [inv_inv]; exact congr($(s.apply_eigenvectorBasis rfl i).1)⟩

theorem Reached.factor (r : Reached B d x) (h : IsHecke f B Φ) (P : Parts C C₁ C₂) {B' : _ → End ℂ W} (J : V →ₗ[ℂ] W) (e : ∀ s x, J (B (P.node s) x) = B' s (J x)) :
    Reached B' d (J x) := by
  obtain ⟨S, z, dim, m⟩ := r
  refine ⟨{y | y ∈ (reach B S).map J ∧ ∀ i, B' (.inl i) y = 0}, fun _ m => m.2, (Submodule.rank_mono (reach_le (U := (reach B S).map J) (fun _ m => m.1)
    fun s _ ⟨x, m, k⟩ => ⟨_, step_reach _ m, k ▸ e s x⟩)).trans ((rank_map_le ..).trans dim), (show reach B S ≤ (reach B' _).comap J from Submodule.span_le.2 ?_) m⟩
  rintro _ ⟨u, f, m, rfl⟩
  obtain ⟨l, y, m, z, k⟩ : ∃ l : List C₁.Node, ∃ y ∈ reach B S, (∀ i, B (P.node (.inl i)) y = 0) ∧ (u.map B).prod f = (l.map (B ∘ P.node)).prod y := by
    refine u.rec ⟨[], f, Submodule.subset_span ⟨[], f, m, rfl⟩, fun _ => z f m _, rfl⟩ fun s u ⟨l, y, m, z, k⟩ => ?_
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := P.node_cases s
    · exact ⟨t :: l, y, m, z, by simp [k]⟩
    have c (s x) : B (P.symm.node t) (B (P.node s) x) = B (P.node s) (B (P.symm.node t) x) := congr($((P.hecke_comm h s t).symm.eq) x)
    exact ⟨l, B _ y, step_reach _ m, fun i => by rw [← c, z, map_zero], (congrArg (B _) k).trans (map_word _ c ..)⟩
  exact Submodule.subset_span ⟨l, J y, ⟨⟨y, m, rfl⟩, by simp [← e, z]⟩, k ▸ (map_word J e ..).symm⟩

theorem exists_lower (w : C.AffWeyl) : ∃ K ≥ (0 : ℝ), ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {B : _ → End ℂ V} {q : ℕ} {nz Φ x M},
    IsHecke (atV (.mk0 (√q : ℂ) nz)⁻¹) B Φ → (∀ y : C.AffWeyl, y.length < w.length → ‖Φ y x‖ ≤ M) → ‖kl B w x - Φ w x‖ ≤ K * M := by
  let h : Soergel.Hecke C := classOf (exists_isKazhdanLusztigElement w).choose - .single w 1
  have (p : LaurentPolynomial ℤ) : ∃ K, ∀ v : ℂˣ, ‖v.1‖ ≤ 1 → (∀ k, p.coeff k ≠ 0 → 0 < k) → ‖atV v p‖ ≤ |K| := ⟨p.coeff.sum fun _ a => ‖(a : ℂ)‖, fun v le pos => by
    conv_lhs => rw [← p.sum_coeff_single, map_finsuppSum]
    refine (norm_sum_le_of_le _ fun k m => ?_).trans (le_abs_self _)
    simpa [atV] using mul_le_of_le_one_right (abs_nonneg (p.coeff k : ℝ)) (zpow_le_one₀ (by simp) le (pos k (by simpa using m)).le)⟩
  choose K le using this
  refine ⟨∑ y ∈ h.support, |K (h y)|, by positivity, fun {V _ _ B q nz Φ x M} hecke low => ?_⟩
  rw [show kl B w x - Φ w x = expand (atV (.mk0 (√q : ℂ) nz)⁻¹) Φ h x by simp [h, kl, hecke.comb_eq], Finset.sum_mul]
  refine (congrArg norm (LinearMap.sum_apply ..)).trans_le (norm_sum_le_of_le _ fun y m => (norm_smul ..).trans_le (mul_le_mul
    (le _ _ ?_ fun k n => ((exists_isKazhdanLusztigElement w).choose_spec.lower y k n).2) (low y ?_) (norm_nonneg _) (abs_nonneg _)))
  · simpa [abs_of_nonneg, inv_le_one_iff₀] using .inr (Nat.one_le_iff_ne_zero.2 (by simpa using nz))
  · exact by_contra fun no => Finsupp.mem_support_iff.1 m (LaurentPolynomial.ext fun k => by_contra fun n => no ((exists_isKazhdanLusztigElement w).choose_spec.lower y k n).1)

variable (G) in
def Bounded (N p d : ℕ) (w : C.AffWeyl) : Prop := ∃ c ≥ (0 : ℝ), ∀ᶠ z : ℕ × ℕ in atTop.curry atTop, ∀ (E : Type) [Field E] [NumberField E] (v : Place E),
  (p : 𝓞 E) ∈ v.asIdeal → v.asIdeal.absNorm = z.1 → v.asIdeal.ramificationIdx ℤ = z.2 →
    ∀ (X : Host G) x, Reached (cop (disc v) (X.rep v)) d x → ‖kl (cop (disc v) (X.rep v)) w x‖ ≤ c * z.1 ^ N * ‖x‖

variable {p : ℕ}

theorem bounded_of_length {w : C.AffWeyl} {N} (le : w.length ≤ N) : Bounded G N p d w := by
  obtain ⟨K, _, lower⟩ := exists_lower w
  refine ⟨1 + K, by positivity, .of_forall fun z E _ _ v _ e _ X x _ => ?_⟩
  suffices ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π : G.points _ →* H ≃ₗᵢ[ℂ] H) (x), ‖kl (cop (disc v) π) w x‖ ≤ (1 + K) * z.1 ^ N * ‖x‖ from this ..
  intro H _ _ π x
  obtain ⟨Φ, hecke, val⟩ := exists_hecke (disc v) π
  have one : (1 : ℝ) ≤ z.1 := mod_cast e ▸ Nat.one_le_iff_ne_zero.2 (Spectrum.absNorm_ne_zero v)
  have (y : C.AffWeyl) (l : y.length ≤ N) : ‖Φ y x‖ ≤ z.1 ^ N * ‖x‖ := by
    rw [← innerSL_apply_norm ℂ]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
    have := val ⟨_, G.scheme_eq_points.le (G.affLift_mem (disc v) y)⟩ η x
    rw [pos_affLift] at this
    rw [innerSL_apply_apply, norm_inner_symm, this, norm_mul, residues_disc, e, mul_assoc]
    refine mul_le_mul ?_ ((norm_inner_le_norm ..).trans (by simp [mul_comm])) (norm_nonneg _) (by positivity)
    simpa [abs_of_nonneg] using (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_self_iff.2 (.inr one)) _).trans (pow_le_pow_right₀ one l)
  linear_combination norm_le_insert' (kl (cop (disc v) π) w x) (Φ w x) + this w le + lower hecke fun y l => this y (by omega)

theorem Bounded.factor (P : Parts C C₁ C₂) {N y} (h : Bounded (G.levi P.left) N p d y) : Bounded G N p d (P.aff y) := by
  obtain ⟨c, pos, h⟩ := h
  refine ⟨c, pos, h.mono fun z h E _ _ v m a b X => ?_⟩
  have le (K : Type) [Field K] : (G.levi P.left).points K ≤ G.points K := Subgroup.closure_mono fun _ ⟨_, h⟩ => ⟨_, h⟩
  suffices ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π : G.points _ →* H ≃ₗᵢ[ℂ] H) {M},
      (∀ x, Reached (cop (disc v) (π.comp (Subgroup.inclusion (le _)))) d x → ‖kl (cop (disc v) (π.comp (Subgroup.inclusion (le _)))) y x‖ ≤ M * ‖x‖) →
      ∀ x, Reached (cop (disc v) π) d x → ‖kl (cop (disc v) π) (P.aff y) x‖ ≤ M * ‖x‖ from this _ (h E v m a b ⟨X.G', fun K _ => (le K).trans (X.le K)⟩)
  intro H _ _ π M h x r
  have R := P.respects (disc v) (.id _) (φ := Subgroup.inclusion (le _)) (fun _ => rfl) fun i c => by simp [Units.ext_iff, coe_x, E_simple, E_neg_simple, levi]
  obtain ⟨J, same⟩ : ∃ J : Fix (disc v) π →ₗ[ℂ] Fix (disc v) (π.comp (Subgroup.inclusion (le _))), ∀ x, (J x).1 = x := ⟨Submodule.inclusion fun _ h g m => h _ (R.le m), fun _ => rfl⟩
  have e (s x) : J (cop _ π (P.node s) x) = cop _ _ s (J x) := Subtype.ext ((same _).trans (R.cop .id (fun _ _ => rfl) (same x) s).symm)
  obtain ⟨Φ, hecke, -⟩ := exists_hecke (disc v) π
  convert h _ (r.factor hecke P J e) using 1
  · rw [P.kl_aff hecke, kl, kl, ← map_comb (B := cop _ π ∘ P.node) J e]; exact congr(‖$(same _)‖).symm
  · exact congr(M * ‖$(same x)‖).symm

theorem reached_of_steinberg {E : Type} [Field E] [NumberField E] {v : Place E} {π : G.points _ →* V ≃ₗᵢ[ℂ] V} (h : IsSteinberg (v := v) π x)
    (dim : Module.rank ℂ (translates π x ⊓ Change.fixed π (IwahoriSubgroup₂ G v) :) ≤ d) : Reached (cop (disc v) π) d ⟨x, h.fixed⟩ := by
  refine ⟨{⟨x, h.fixed⟩}, ?_, .trans (Submodule.rank_mono (reach_le (U := (translates π x).comap (Submodule.subtype _)) ?_ fun s y m => ?_)) ?_, Submodule.subset_span ⟨[], _, rfl, rfl⟩⟩
  · rintro _ rfl i
    have e : (⟨G.N i, G.N_mem i⟩ : G.points _) = 1 * Bound.rationalAffineRootSL2 G (disc v) (.inl i) SL2.weyl := Subtype.ext (by simp [Bound.coe_panel_eq_affSL, affineRootSL2, Node.aff, sl_weyl])
    refine Subtype.ext (smul_eq_zero_of_right _ ((heckeOperator_one_eq_add_finsum_orbit _ _ (spread _ π _)).trans ?_))
    rw [← e, spread_mk, map_one]; exact add_eq_zero_iff_eq_neg'.2 (h.sumPanelEqNeg i)
  · exact Set.singleton_subset_iff.2 (Submodule.subset_span ⟨1, by simp⟩)
  · rw [Submodule.mem_comap, Submodule.subtype_apply, coe_cop, Bound.heckeOperator_apply₂]
    exact Submodule.smul_mem _ _ (sum_mem fun c _ => (show translates π x ≤ (translates π x).comap (π c.out).toLinearMap from
      Submodule.span_le.2 (Set.range_subset_iff.2 fun g => Submodule.subset_span ⟨c.out * g, by simp⟩)) m)
  · rwa [← rank_map_eq (Submodule.subtype_injective _), Submodule.map_comap_subtype, inf_comm]

theorem exists_coefficient (c : C.AffWeyl → ℝ) (w : C.AffWeyl) : ∃ K, ∀ {E V : Type} [Field E] [NumberField E] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (v : Place E) {π : G.points _ →* V ≃ₗᵢ[ℂ] V} {ξ} {d N : ℕ} {x : G.points _}, IsSteinberg (v := v) π ξ → Module.rank ℂ (translates π ξ ⊓ Change.fixed π (IwahoriSubgroup₂ G v) :) ≤ d →
      (∀ y : C.AffWeyl, y.length ≤ w.length → ∀ x, Reached (cop (disc v) π) d x → ‖kl (cop (disc v) π) y x‖ ≤ c y * v.asIdeal.absNorm ^ N * ‖x‖) → G.pos (disc v) x = w →
        √v.asIdeal.absNorm ^ w.length * ‖⟪ξ, π x ξ⟫_ℂ‖ ≤ K * v.asIdeal.absNorm ^ N * ‖ξ‖ ^ 2 := by
  have (k : ℕ) : ∀ᶠ K in atTop, ∀ y : C.AffWeyl, y.length < k → ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {B : _ → End ℂ V} {q : ℕ} {nz Φ x M}, 0 ≤ M →
      IsHecke (atV (.mk0 (√q : ℂ) nz)⁻¹) B Φ → (∀ y : C.AffWeyl, y.length < k → ‖kl B y x‖ ≤ c y * M) → ‖Φ y x‖ ≤ K * M := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨K, ih⟩ := ih.exists
      refine ((AffWeyl.finite_length_le k).subset fun _ => Nat.le_of_lt_succ).eventually_all.2 fun y (l : y.length < _) => ?_
      obtain ⟨L, _, lower⟩ := exists_lower y
      filter_upwards [eventually_ge_atTop (c y + L * K)] with K' le V _ _ B q nz Φ x M p h b
      linear_combination norm_le_insert (kl B y x) (Φ y x) + b y l + M * le + lower h fun z _ => ih z (by omega) p h fun z _ => b z (by omega)
  refine (this (w.length + 1)).exists.imp fun K h E V _ _ _ _ v π ξ d N x st dim b e => ?_
  obtain ⟨Φ, hecke, val⟩ := exists_hecke (disc v) π
  replace h := h w (by omega) (M := v.asIdeal.absNorm ^ N * ‖ξ‖) (by positivity) hecke fun y l => (b y (by omega) _ (reached_of_steinberg st dim)).trans_eq (mul_assoc ..)
  have := (norm_inner_le_norm (𝕜 := ℂ) (⟨ξ, st.fixed⟩ : Fix (disc v) π) _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  rw [← e, val, e, residues_disc] at this
  simp [abs_of_nonneg] at this; linear_combination this

variable [Cut.Bound] (rank : ∀ i, ∃ j ≠ i, C.A i j ≠ 0)
include rank

theorem bounded_of_connected (h : Connected C) : ∃ N, ∀ p d w, p.Prime → Bounded G N p d w := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, fun _ _ w _ => bounded_of_length (AffWeyl.induction (by simp) (fun _ s => s.aff.root.exists_simple.choose_spec.elim isEmptyElim) w)⟩
  obtain ⟨⟨N, gaps⟩, z, k, full, tune⟩ := And.intro (gaps_square (G := G.times G) (rank_times rank rank)) (exists_tuning G h)
  refine ⟨k + N + Nat.card C.Root, fun p d w prime => ?_⟩
  by_cases all : Full w⁻¹; swap
  · obtain ⟨u, e, s, no⟩ := by simpa only [Full, not_forall] using all
    exact bounded_of_length (le_add_left (by simpa [e] using h.length_le no))
  obtain ⟨c, gaps⟩ := gaps _ (all.mul (parts C C) full) p prime
  refine ⟨max c 1, by positivity, eventually_curry_iff.2 ?_⟩
  filter_upwards [gaps, tune, eventually_ge_atTop 1] with q gaps ⟨d', tune⟩ one
  filter_upwards [gaps (d + d' + (d + d'))] with r gaps E _ _ v m e ram X x reached
  replace one : (1 : ℝ) ≤ q := mod_cast one
  have big (N : ℕ) : 1 ≤ max c 1 * q ^ N := one_le_mul_of_one_le_of_one_le (le_max_right ..) (one_le_pow₀ one)
  refine reached.norm_le (exists_hecke _ _).choose_spec.1 (inner_cop _ _) (by positivity) fun b couples => (le_self_pow₀ (big _) two_ne_zero).trans' (not_lt.1 fun lt => ?_)
  obtain ⟨s, t, large, st, tune⟩ := tune E v e
  have pb : 0 < b := lt.trans' (by positivity)
  have ps : 0 < s := pos_of_mul_pos_right (one_pos.trans_le large) (by positivity)
  have high : max c 1 * q ^ N ≤ b * s := by
    grw [← lt, pow_add, ← one_le_pow₀ one (n := Nat.card _)]; linear_combination max c 1 * q ^ N * large
  obtain ⟨y, ⟨l, u⟩, no⟩ := gaps E v m e ram ((X.times (.self G)).times (X.times (.self G))) ((b * s) ^ 2) ((b * t) ^ 2)
    (by grw [← le_self_pow₀ ((big _).trans high) two_ne_zero, ← high, ← le_max_left]) (by gcongr)
  have := X.couples_times v _ couples (tune (√y / b) ⟨(lt_div_iff₀' pb).2 (Real.lt_sqrt_of_sq_lt l), (div_lt_iff₀' pb).2 ((Real.sqrt_lt' (mul_pos pb (ps.trans st))).2 u)⟩)
  replace this := Host.couples_times v _ _ this this
  rw [mul_div_cancel₀ _ pb.ne', Real.mul_self_sqrt ((sq_nonneg _).trans l.le)] at this
  exact no this

theorem exists_bounded : ∃ N, ∀ p d w, p.Prime → Bounded G N p d w := by
  classical
  induction e : Fintype.card ι using Nat.strong_induction_on generalizing ι with | _ r ih
  by_cases h : Connected C
  · exact bounded_of_connected rank h
  obtain ⟨P, zero, i, j, a, b⟩ := by simpa only [Connected, not_forall] using h
  let S : Parts C _ _ := ⟨C.inclusion P, C.inclusion (¬P ·), fun j => (em (P j)).imp (⟨⟨j, ·⟩, rfl⟩) (⟨⟨j, ·⟩, rfl⟩), fun i j => zero i j i.2 j.2⟩
  obtain ⟨N, left⟩ := ih _ (e ▸ Fintype.card_subtype_lt b) (G := G.levi S.left)
    (fun i => have ⟨j, ne, k⟩ := rank i; ⟨⟨j, not_imp_comm.1 (zero i j i.2) k⟩, Subtype.coe_ne_coe.1 ne, k⟩) rfl
  obtain ⟨N', right⟩ := ih _ (e ▸ Fintype.card_subtype_lt (p := (¬P ·)) (not_not.2 a)) (G := G.levi S.right)
    (fun i => have ⟨j, ne, k⟩ := rank i; ⟨⟨j, fun p => k ((C.finite.zero_comm _ _).1 (zero j i p i.2))⟩, Subtype.coe_ne_coe.1 ne, k⟩) rfl
  refine ⟨N + N', fun p d w prime => ?_⟩
  obtain ⟨y, z, rfl⟩ := S.exists_eq w
  obtain ⟨⟨c, _, left⟩, c', _, right⟩ := And.intro ((left p d y prime).factor S) ((right p d z prime).factor S.symm)
  refine ⟨c * c', by positivity, ?_⟩
  filter_upwards [left, right] with q left right E _ _ v m a b X x r
  obtain ⟨Φ, hecke, -⟩ := exists_hecke (disc v) (X.rep v)
  rw [S.kl_mul hecke, ← S.kl_aff hecke, ← S.symm.kl_aff hecke, End.mul_apply]
  grw [left E v m a b X _ (r.imp fun _ h => ⟨h.1, h.2.1, kl_reach _ h.2.2⟩), right E v m a b X x r]
  exact le_of_eq (by ring)

theorem heckeBound : G.HeckeBound := (exists_bounded (G := G) rank).imp fun N h p d w prime => by
  choose c pos h using fun y => h p d y prime
  obtain ⟨K, bound⟩ := exists_coefficient (G := G) c w
  refine ⟨K, (eventually_curry_iff.1 ((AffWeyl.finite_length_le w.length).eventually_all.2 fun y _ => h y)).mono fun q h =>
    (eventually_atTop.1 h).imp fun _ h E _ _ v m e deep ξ st dim x k => ?_⟩
  exact e ▸ bound v st dim (fun y l => e ▸ h _ deep y l E v m e rfl (.self G)) k

end ArthurParameters.Ramified
