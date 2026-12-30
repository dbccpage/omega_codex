import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TameFreeQuotients
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Annulus
noncomputable section
open Filter Topology IsLocalRing
namespace ArtinSoluble.L.Edge
open Iwasawa Chars
variable {p : ℕ} [hp : Fact p.Prime] {G Λ C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C]
  [NormedCommRing A] [NormedAlgebra C A] [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A}
  (E : Edge p G) (hι : IsPoint ι) {x : E.𝔸 Λ} [IsAdicComplete (maximalIdeal Λ) Λ] [CompleteSpace C] [IsAlgClosed C]

open Laurent in
theorem ann_uniform (c : ℕ) : ∀ᶠ χ in E.near C, ∀ f : Chars G C → C, E.HolAt (c + 1) f →
    Ann ‖E.t χ‖ fun x => f (E.centre χ * E.top.line x) := by
  obtain ⟨d, hd⟩ := (HolNear.t_inv (C := C)).comp E.isHom_top
  obtain ⟨m, hm⟩ := E.top.exists_pow_le C (d := E.γ) trivial E.ℓ_γ
  filter_upwards [E.eventually_nearSet C 1, E.eventually_nearSet C (m * (c + 1)), (E.tendsto_t_near_rim C).eventually
    (eventually_rim_forall_norm_le ((E.top.tendsto_line C).eventually (hm.and (E.top.eventually_nearSet C (d + 1)))))] with χ h0 h k f hf
  refine hf.ann' E.top_D (norm_pos_iff.2 (E.t_ne_zero h0)) (fun x x0 x1 => E.centre_mul_mem h (E.top.line_spec x1).2 ?_) ?_
  · rw [pow_mul]; gcongr
    refine le_trans ?_ (k x x0 x1).1
    rw [E.top.t_line x1]; gcongr
  · have := hd.ann E.top_D (k _ le_rfl (E.norm_t_lt χ)).2
    simp only [centre, E.top.t_line (E.norm_t_lt χ), div_self', one_mul] at this
    simp only [t_centre_mul]
    exact this

open Laurent in
theorem zero_uniform (c : ℕ) : ∀ᶠ χ in E.near C, ∀ f : Chars G C → C, E.HolAt (c + 1) f → (∀ᶠ ψ in E.near C, f ψ = 0) → f χ = 0 := by
  have := rim_neBot_of_pos p C one_pos
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  filter_upwards [E.ann_uniform c, (E.tendsto_t_near_rim C).eventually (eventually_rim_lt_norm C (Pow.inv_p_lt p))] with χ h ⟨tp, t1⟩ f hf k
  have t0 := (Pow.inv_p_pos p).trans tp
  obtain ⟨a, ha⟩ := (h f hf).exists_series (norm_pos_iff.1 t0) t1
  obtain ⟨x, x1, hx⟩ : ∃ x : C, ‖x‖ < 1 ∧ E.centre χ * E.top.line x = χ :=
    ⟨_, E.top.norm_t_lt (E.line (E.t χ)), by rw [line_t E.top_D (E.line_spec t1).2, centre_mul_line]⟩
  have x0 : ‖E.t χ‖ ≤ ‖x‖ := by rw [← hx, t_centre_mul]; exact line_mem_ball E.top_D x1 le_rfl _ trivial
  have hr := (eventually_rim_lt_norm C t1).mono fun y h => ha y h.1.le h.2
  replace k := k.filter_mono (E.along_le χ)
  rw [← along_centre, ← top_along, eventually_along E.top_D] at k
  have e (m) := norm_le_zero_iff.1 (cauchy_norm_coeff_le_of_eventually_rim (hr.and (k.mono fun _ => norm_le_zero_iff.2)) m)
  simpa [hx, e] using (ha x x0 x1).tsum_eq.symm

theorem zero_uniform' [FiniteDimensional C A] (c : ℕ) :
    ∀ᶠ χ in E.near C, ∀ f : Chars G C → A, E.HolAt (c + 1) f → (∀ᶠ ψ in E.near C, f ψ = 0) → f χ = 0 :=
  (E.zero_uniform c).mono fun χ h f hf z => (Module.forall_dual_apply_eq_zero_iff C _).1 fun L =>
    h _ (hf.map L.toContinuousLinearMap) (z.mono fun _ e => by simp [e])

theorem tame_mem {ν χ : Chars G C} {c} (h : ∀ d ∈ E.D, ν d = 1) (k : χ ∈ E.nearSet C c) : χ * ν ∈ E.nearSet C c := by
  simpa +contextual [nearSet, t, h, E.γ_mem] using k

variable {E} in
theorem HolAt.tame {ν : Chars G C} {c} {f : Chars G C → A} (k : E.HolAt (c + 1) f) (h : ∀ d ∈ E.D, ν d = 1) : E.HolAt (c + 1) fun χ => f (χ * ν) :=
  E.holAt_iff.2 fun U hU => (k.unif (hU.mul (.singleton ν))).comp (E.laurent_bdd hU) (· * ν) (fun _ m => ⟨Set.mul_mem_mul m.1 rfl, E.tame_mem h m.2⟩) (by
    rintro _ ⟨g, n, rfl⟩
    exact ((UnifLim.of_mem (M := E.laurent C) ⟨g, n, rfl⟩).mul (E.laurent_bdd hU) (.const (ν g : C))).congr fun χ _ => by simp [t, h _ E.γ_mem, mul_assoc])

theorem exists_inverse [NormOneClass A] {X : Type} {M : Submonoid (X → C)} {U} {f : X → A} (b : UnifLim.Bdd M U) (h : UnifLim M U f)
    (k : ∀ x ∈ U, ‖f x - 1‖ ≤ 1 / 2) : ∃ g, UnifLim M U g ∧ ∀ x ∈ U, f x * g x = 1 := by
  simp only [norm_sub_rev _ (1 : A)] at k
  exact ⟨_, .tsum_of_summable (fun n : ℕ => ((UnifLim.const 1).sub h).pow b n) summable_geometric_two fun n x m => by grw [norm_pow_le, k x m],
    fun x m => by simpa using mul_neg_geom_series _ ((k x m).trans_lt one_half_lt_one)⟩

theorem comp_mem_span {F : Type} [CommGroup F] [TopologicalSpace F] [IsFiniteZpModule p F] [Finite F] (π : G →ₜ* F) (f : C(F, C)) :
    f.comp π.toContinuousMap ∈ Submodule.span C (toFn '' {ν : Chars G C | IsOfFinOrder ν}) := by
  have : FiniteDimensional C C(F, C) := .of_injective (ContinuousMap.coeFnLinearMap C) DFunLike.coe_injective
  have h := dense_span_range F C f
  rw [(Submodule.closed_of_finiteDimensional _).closure_eq] at h
  induction h using Submodule.span_induction with
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ a b => exact Submodule.add_mem _ a b
  | smul s _ _ a => rw [ContinuousMap.smul_comp]; exact Submodule.smul_mem _ s a
  | mem _ h =>
    obtain ⟨ν, rfl⟩ := h
    have e : ν ^ Nat.card F = 1 := ContinuousMonoidHom.ext fun g => by rw [ContinuousMonoidHom.pow_apply, ← map_pow, pow_card_eq_one', map_one]; rfl
    have := (pull π).isOfFinOrder (isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.card_pos, e⟩)
    exact Submodule.subset_span ⟨pull π ν, this, rfl⟩

theorem exists_fourier {Q : Type} [CommGroup Q] [TopologicalSpace Q] [IsFiniteZpModule p Q] (w : C(Q, ℤ)) (ρ : C(Q, G)) {U : Set (Chars G C)} (hU : Affinoid U)
    {ε : ℝ} (ε0 : 0 < ε) : ∃ (J : Type) (_ : Fintype J) (q : J → Q) (e : J → C(Q, C)), (∀ j, e j ∈ Submodule.span C (toFn '' {ν | IsOfFinOrder ν})) ∧
      ∀ χ ∈ U, ∀ g, ‖∑ j, (w (q j) * χ (ρ (q j)) : C) * e j g - w g * χ (ρ g)‖ ≤ ε := by
  classical
  obtain ⟨V, hV⟩ := IsFiniteZpModule.exists_openSubgroup (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : Q))
    (P := fun v g => w (g * v) - w g = 0 ∧ ∀ χ ∈ U, ‖(χ (ρ (g * v) / ρ g) : C) - 1‖ ≤ ε) fun g _ => .and
      ((Continuous.tendsto' (f := fun z : Q × Q => w (z.2 * z.1) - w z.2) (by fun_prop) (1, g) 0 (by simp)).eventually (p := (· = 0)) (by simp))
      ((Continuous.tendsto' (f := fun z : Q × Q => ρ (z.2 * z.1) / ρ z.2) (by fun_prop) (1, g) 1 (by simp)).eventually (hU.equi ε ε0)))
  have : IsClosed (V.toSubgroup : Set Q) := V.isClosed
  let π : Q →ₜ* Q ⧸ V.toSubgroup := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  let L (f : C(Q ⧸ V.toSubgroup, C)) := f.comp π.toContinuousMap
  refine ⟨Q ⧸ V.toSubgroup, .ofFinite _, Quotient.out, fun j => L ⟨fun k => if k = j then 1 else 0, continuous_of_discreteTopology⟩, fun j => ?_, fun χ h g => ?_⟩
  · exact comp_mem_span (p := p) π _
  obtain ⟨v, e⟩ := QuotientGroup.mk_out_eq_mul V.toSubgroup g
  obtain ⟨a, b⟩ := hV v.2 g trivial
  simp only [show ∀ f, L f g = f g from fun _ => rfl, ContinuousMap.coe_mk, mul_boole, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  grw [e, sub_eq_zero.1 a, ← mul_sub, norm_mul, IsUltrametricDist.norm_intCast_le_one]
  simpa [div_sub_one, norm_eq_one χ] using b χ h

include hι

variable {E} in
theorem TameBasis.exists_measure_le (B : E.TameBasis) (hx : x.IsOver) : ∃ M : ℝ, ∀ᶠ χ : Chars G C in E.near C, ∃ μ : C(G ⧸ E.D, C) →L[C] A,
    (∀ φ, ‖μ φ‖ ≤ (1 - ‖E.t χ‖)⁻¹ * M * ‖φ‖) ∧ (∀ ν, μ (toFn ν) = E.val ι x (χ * ν.comp E.toTame)) ∧ ∀ i (φ : C(G ⧸ E.D, C)),
      (∀ g : G, χ g * φ g = B.w i g * χ (B.r g)) → μ φ = E.units.val ι (B.coeff Λ i x) (χ.comp E.incl) := by
  obtain ⟨c, m, b, hb⟩ := hx
  obtain ⟨M, H⟩ := E.exists_small C hι
  refine ⟨M / (p : ℝ)⁻¹ ^ m, ?_⟩
  filter_upwards [H (c + 1), E.eventually_nearSet C (c + 1), E.eventually_mul_ball (E.eventually_conv hι c) one_pos,
    (E.isHom_incl.tendsto C).eventually (E.units.eventually_conv hι c)] with χ h1 h2 h3 h4
  have hM : ∀ a, ‖ι a‖ ≤ M := by simpa using h1.1 0
  have t0 := norm_pos_iff.2 (E.t_ne_zero h2)
  obtain ⟨L, hL⟩ : ∃ L : ℕ → C(G ⧸ E.D, C) →ₗ[C] A, ∀ k φ, L k φ = (E.t χ ^ (c * k + m))⁻¹ • integ ι (b k) fun g : G => χ g * φ g :=
    ⟨fun k => (E.t χ ^ (c * k + m))⁻¹ • (integCLM hM (b k)).toLinearMap ∘ₗ LinearMap.mulLeft C (toFn χ) ∘ₗ
      (ContinuousMap.compRightAlgHom C C E.toTame.toContinuousMap).toLinearMap, fun _ _ => rfl⟩
  have h5 φ k : ‖L k φ‖ ≤ ‖E.t χ‖ ^ k * (M / ‖E.t χ‖ ^ m) * ‖φ‖ := by
    have := norm_integ_of_mem (by positivity) h1.1 E.D (s := {d | d ∈ E.D ∧ E.ℓ d = 1}) (fun _ h => h.1) (χ := χ)
      (fun d hd => h2.2 d hd.1 hd.2) (f := fun g : G => χ g * φ g) (B := ‖φ‖)
      ((continuous_val χ).mul (φ.continuous.comp QuotientGroup.continuous_mk))
      (fun g => by simpa [norm_eq_one χ] using φ.norm_coe_le_norm g)
      (fun d hd g => by simp [(QuotientGroup.eq_one_iff d).2 hd, mul_assoc]) k _ (hb.mem k)
    rw [hL, norm_smul, norm_inv, norm_pow]
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by field_simp; ring)
  have h6 (φ : C(G ⧸ E.D, C)) := ((hasSum_geometric_of_lt_one t0.le (E.norm_t_lt χ)).mul_right (M / ‖E.t χ‖ ^ m)).mul_right ‖φ‖
  have h7 φ : Summable (L · φ) := .of_norm_bounded (h6 φ).summable (h5 φ)
  obtain ⟨μ, hμ⟩ : ∃ μ : C(G ⧸ E.D, C) →L[C] A, ∀ φ, μ φ = ∑' k, L k φ :=
    ⟨LinearMap.mkContinuous ⟨⟨fun φ => ∑' k, L k φ, fun a b => by simpa using (h7 a).tsum_add (h7 b)⟩,
      fun a b => by simpa using (h7 b).tsum_const_smul a⟩ _ fun φ => tsum_of_norm_bounded (h6 φ) (h5 φ), fun _ => rfl⟩
  refine ⟨μ, fun φ => ?_, fun ν => ?_, fun i φ e => ?_⟩
  · have := sub_pos.2 (E.norm_t_lt χ); have := (norm_nonneg _).trans (hM 0); have := pow_pos (Pow.inv_p_pos p) m; have := E.le_norm_t h2
    rw [hμ]; exact (tsum_of_norm_bounded (h6 φ) (h5 φ)).trans (by gcongr)
  · have := (Bdry.Conv.hasSum (h3 _ (mem_ball_of_eq_one le_rfl (E.comp_toTame ν))) hb).tsum_eq
    rw [hμ, val, ← this, show E.t (χ * ν.comp E.toTame) = E.t χ by rw [t, Chars.mul_apply, E.comp_toTame ν _ E.γ_mem, mul_one, t]]
    exact tsum_congr fun k => hL k _
  · have := (Bdry.Conv.hasSum h4 (B.hasExp i hb)).tsum_eq
    rw [hμ, val, ← this]
    refine tsum_congr fun k => ?_
    simp only [hL, e]
    exact congrArg _ (B.integ_e hι i (b k) (toFn (χ.comp E.incl))).symm

def FinTame (ν : Chars G C) : Prop := IsOfFinOrder ν ∧ ∀ d ∈ E.D, ν d = 1

variable (C) in
theorem exists_one (hx : x.IsOver) (prim : x.Primitive) : ∀ᶠ c in atTop, ∀ U, Affinoid U → ∀ P : (Chars G C → A) → Prop,
    (∀ ν, E.FinTame ν → P fun χ => E.val ι x (χ * ν)) → (∀ h k, P h → P k → P (h + k)) →
    (∀ h k, UnifLim (E.laurent C) (U ∩ E.nearSet C (c + 1)) h → P k → P (h * k)) → ∃ h, P h ∧ ∀ χ ∈ U ∩ E.nearSet C (c + 1), ‖h χ - 1‖ ≤ 1 / 2 := by
  obtain ⟨B⟩ := E.nonempty_tameBasis
  obtain ⟨i, hi⟩ := B.exists_isUnit fun h => prim (Ideal.le_radical h)
  obtain ⟨u, hu⟩ := hi.exists_right_inv
  have ov := (B.isOver i hx).of_mul_eq_one hu
  obtain ⟨hol, N, bd⟩ := (E.units.overFun_val (C := C) hι ov).comp E.isHom_incl
  obtain ⟨M, meas⟩ := B.exists_measure_le (C := C) hι hx
  obtain ⟨ρ, hρ⟩ : ∃ ρ : C(G ⧸ E.D, ℤ × G), ∀ g : G, ρ g = (B.w i g, (B.r g).1 / g) := by
    refine ⟨⟨_, ((B.w i).continuous.prodMk (B.r.continuous.subtype_val.div' continuous_id)).quotient_lift
      (s := QuotientGroup.leftRel E.D) fun g g' e => ?_⟩, fun _ => rfl⟩
    obtain ⟨d, rfl⟩ : ∃ d : E.D, g' = d * g := ⟨⟨_, QuotientGroup.leftRel_apply.1 e⟩, by simp⟩
    simp [B.w_mul, B.r_mul]
  filter_upwards [hol.eventually, E.eventually_near'.1 bd, E.eventually_near'.1 meas, E.eventually_near'.1 ((E.isHom_incl.tendsto C).eventually
    ((E.units.val_one hι).and (E.units.val_mul hι (B.isOver i hx) ov)))] with c hol bd meas one U hU P gen add mul
  choose! μ le val co using meas
  obtain ⟨r, -, r1, ball⟩ := hU.subset_ball
  obtain ⟨ε, ε0, lt⟩ := exists_pos_mul_lt one_half_pos (N * ((1 - r)⁻¹ * |M|))
  obtain ⟨J, _, q, e, mem, near⟩ := exists_fourier (.comp .fst ρ) (.comp .snd ρ) hU ε0
  have zero : P 0 := by simpa using mul 0 _ (.const 0) (gen 1 ⟨.one, fun _ _ => rfl⟩)
  have sm : ∀ {a : Chars G C → C} {k}, Hol a → P k → P fun χ => a χ • k χ := fun h k => by
    simpa [Pi.mul_def] using mul _ _ (((h.smul (.const (1 : A))).holAt E _).unif hU) k
  have : ∀ f ∈ Submodule.span C (toFn '' {ν | IsOfFinOrder ν}), ∃ k, P k ∧ ∀ χ ∈ E.nearSet C (c + 1), μ χ f = k χ := fun f h => by
    induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨ν, h, rfl⟩ := h; exact ⟨_, gen _ ⟨(pull E.toTame).isOfFinOrder h, E.comp_toTame ν⟩, (val · · ν)⟩
    | zero => exact ⟨0, zero, by simp⟩
    | add _ _ _ _ a b => obtain ⟨_, a, e⟩ := a; obtain ⟨_, b, f⟩ := b; exact ⟨_, add _ _ a b, fun χ h => by simp [e χ h, f χ h]⟩
    | smul s _ _ a => obtain ⟨_, a, e⟩ := a; exact ⟨_, sm (.const s) a, fun χ h => by simp [e χ h]⟩
  choose k hk ek using fun j => this _ (mem j)
  refine ⟨_, mul _ _ (hol.unif hU) (Finset.univ.sum_induction _ P add zero fun j _ =>
    sm ((Hol.const ((ρ (q j)).1 : C)).mul (.apply (ρ (q j)).2)) (hk j)), fun χ ⟨m, h⟩ => ?_⟩
  let φ : C(G ⧸ E.D, C) := ⟨fun g => (ρ g).1 * χ (ρ g).2, by fun_prop⟩
  have r0 := sub_pos.2 r1; have t0 := sub_pos.2 (E.norm_t_lt χ); have tr : ‖E.t χ‖ ≤ r := ball m _ trivial
  have small : ‖∑ j, φ (q j) • e j - φ‖ ≤ ε := (ContinuousMap.norm_le _ ε0.le).2 fun g => by simpa [φ] using near χ m g
  have := (norm_mul_le_of_le (bd χ h) ((le χ h (∑ j, φ (q j) • e j - φ)).trans (show _ ≤ (1 - r)⁻¹ * |M| * ε by nth_grw 1 [le_abs_self M]; gcongr))).trans ((mul_assoc ..).ge.trans lt.le)
  rw [map_sub, co χ h i φ fun g => by simp [φ, hρ]; field_simp, mul_sub, mul_comm _ (E.units.val ..), ← (one χ h).2, hu, (one χ h).1] at this
  simpa [ek _ χ h, φ] using this

theorem exists_holNear_ratio [NormOneClass A] [FiniteDimensional C A] (hx : x.IsOver) (prim : x.Primitive) {y : Chars G C → A} (hy : E.HolNear y)
    (cross : ∀ ν, E.FinTame ν → ∀ᶠ χ in E.near C, y (χ * ν) * E.val ι x χ - y χ * E.val ι x (χ * ν) = 0) :
    ∃ s : Chars G C → A, E.HolNear s ∧ ∀ᶠ χ in E.near C, ∀ a, (∀ ν, E.FinTame ν → y (χ * ν) = a * E.val ι x (χ * ν)) ↔ s χ = a := by
  obtain ⟨d, yd, xd⟩ := (hy.eventually.and (E.overFun_val (C := C) hι hx).1.eventually).exists
  obtain ⟨c, one, zero, le⟩ := ((E.exists_one C hι hx prim).and ((E.eventually_near'.1 (E.zero_uniform' (A := A) (C := C) d)).and (eventually_ge_atTop d))).exists
  have cross := fun χ h ν (t : E.FinTame ν) => sub_eq_zero.1 (zero χ h _ (((yd.tame t.2).mul xd).sub (yd.mul (xd.tame t.2))) (cross ν t))
  have yd := yd.mono (Nat.succ_le_succ le); have xd := xd.mono (Nat.succ_le_succ le)
  let Is (χ : Chars G C) (a : A) := ∀ ν, E.FinTame ν → y (χ * ν) = a * E.val ι x (χ * ν)
  have key : ∀ U, Affinoid U → ∃ k, UnifLim (E.laurent C) (U ∩ E.nearSet C (c + 1)) k ∧ ∀ χ ∈ U ∩ E.nearSet C (c + 1), ∀ a, Is χ a ↔ k χ = a := fun U hU => by
    have b := E.laurent_bdd (c := c + 1) hU
    obtain ⟨h, ⟨uh, k, uk, e⟩, near⟩ := one U hU (fun h => UnifLim (E.laurent C) (U ∩ E.nearSet C (c + 1)) h ∧
        ∃ k, UnifLim (E.laurent C) (U ∩ E.nearSet C (c + 1)) k ∧ ∀ χ ∈ E.nearSet C (c + 1),
          (∀ a, Is χ a → k χ = a * h χ) ∧ ∀ ν, E.FinTame ν → y (χ * ν) * h χ = k χ * E.val ι x (χ * ν))
      (fun ν t => ⟨(xd.tame t.2).unif hU, _, (yd.tame t.2).unif hU, fun χ h => ⟨fun a i => i ν t, fun ξ s => by
        simpa only [mul_assoc, mul_inv_cancel_left] using cross _ (E.tame_mem t.2 h) (ν⁻¹ * ξ) ⟨t.1.inv.mul s.1, fun d h => by simp [t.2 d h, s.2 d h]⟩⟩⟩)
      (fun _ _ ⟨u, _, v, e⟩ ⟨u', _, v', f⟩ => ⟨u.add u', _, v.add v', fun χ h => ⟨fun a i => by simp only [(e χ h).1 a i, (f χ h).1 a i, Pi.add_apply, mul_add],
        fun ν t => by simp only [Pi.add_apply, mul_add, add_mul, (e χ h).2 ν t, (f χ h).2 ν t]⟩⟩)
      fun g _ w ⟨u, _, v, e⟩ => ⟨w.mul b u, _, w.mul b v, fun χ h => ⟨fun a i => by simp only [Pi.mul_apply]; linear_combination g χ * (e χ h).1 a i,
        fun ν t => by simp only [Pi.mul_apply]; linear_combination g χ * (e χ h).2 ν t⟩⟩
    obtain ⟨g, ug, inv⟩ := exists_inverse b uh near
    refine ⟨_, uk.mul b ug, fun χ m a => ⟨fun i => ?_, ?_⟩⟩
    · simp only [(e χ m.2).1 a i, mul_assoc, inv χ m, mul_one]
    · rintro rfl ν t; linear_combination g χ * (e χ m.2).2 ν t - y (χ * ν) * inv χ m
  choose k uk hk using key
  exact ⟨fun χ => k _ (.singleton χ) χ, ⟨c, E.holAt_iff.2 fun U hU => (uk U hU).congr fun χ h => (hk U hU χ h _).1 ((hk _ (.singleton χ) χ ⟨rfl, h.2⟩ _).2 rfl)⟩,
    E.eventually_near.2 ⟨_, fun χ h => hk _ (.singleton χ) χ ⟨rfl, h⟩⟩⟩

end ArtinSoluble.L.Edge
