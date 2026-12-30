import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.PuncturedPlane.Cusps
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.RiemannSurfaces.TaylorTwoConstants

open Matrix Topology Filter Complex Metric Polynomial
open scoped Kronecker
noncomputable section
namespace MumfordTateTateForms.Q
open MumfordTateTateForms.V (UniversalCover₂)
variable {S : Finset ℂ} {x : Pl S} {K : IntermediateField ℚ ℂ} {n : ℕ} {Δ : Cusped K n} {F : Type} [Fintype F] [DecidableEq F]

theorem add_mem_ball_iff_mem_ball_sub {c a w : ℂ} {r : ℝ} : c + w ∈ ball a r ↔ w ∈ ball (a - c) r := by
  simp only [mem_ball, dist_eq_norm]; rw [show c + w - a = w - (a - c) by ring]

open Classical in
def translationChart (x0 : Pl S) (c a : ℂ) (r : ℝ) (h : ∀ s ∈ S, s ∉ ball a r) : OpenPartialHomeomorph ℂ (Pl S) where
  toFun w := if hw : c + w ∈ S then x0 else ⟨c + w, hw⟩
  invFun q := q.1 - c
  source := ball (a - c) r
  target := {q | q.1 ∈ ball a r}
  map_source' w hw := by
    have hS : c + w ∉ S := fun k => h _ k (add_mem_ball_iff_mem_ball_sub.2 hw)
    simp only [Set.mem_setOf_eq, dif_neg hS]; exact add_mem_ball_iff_mem_ball_sub.2 hw
  map_target' q hq := by
    apply add_mem_ball_iff_mem_ball_sub.1; rw [show c + (q.1 - c) = q.1 by ring]; exact hq
  left_inv' w hw := by
    have hS : c + w ∉ S := fun k => h _ k (add_mem_ball_iff_mem_ball_sub.2 hw)
    simp only [dif_neg hS]; ring
  right_inv' q hq := by
    have e : c + (q.1 - c) = q.1 := by ring
    have hS : c + (q.1 - c) ∉ S := by rw [e]; exact q.2
    simp only [dif_neg hS]; exact Subtype.ext e
  open_source := isOpen_ball
  open_target := isOpen_ball.preimage continuous_subtype_val
  continuousOn_toFun := by
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2
      ((continuous_const.add continuous_id : Continuous fun w : ℂ => c + w).continuousOn.congr fun w hw => ?_)
    have hS : c + w ∉ S := fun k => h _ k (add_mem_ball_iff_mem_ball_sub.2 hw)
    simp [Function.comp, dif_neg hS]
  continuousOn_invFun := (continuous_subtype_val.sub continuous_const).continuousOn

theorem lmW6_ball (p : Pl S) : ∃ r > 0, ∀ s ∈ S, s ∉ ball p.1 r := by
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 S.finite_toSet.isClosed.isOpen_compl p.1 p.2
  exact ⟨r, hr, fun s hs k => hb k hs⟩

theorem good_ball_of_punctures_not_mem {a : ℂ} {r : ℝ} (hr : 0 < r) (x0 : Pl S) (h : ∀ s ∈ S, s ∉ ball a r) :
    V.Good {q : Pl S | q.1 ∈ ball a r} :=
  V.good_of_ball (translationChart x0 a a r h) hr (show ball (a - a) r = ball 0 r by rw [sub_self])

theorem lmW6_good (p : Pl S) : ∃ U, V.Good U ∧ p ∈ U := by
  obtain ⟨r, hr, h⟩ := lmW6_ball p
  exact ⟨_, good_ball_of_punctures_not_mem hr p h, mem_ball_self hr⟩

theorem puncturedPlane_pathConnected : PathConnectedSpace (Pl S) :=
  isPathConnected_iff_pathConnectedSpace.1
    (S.countable_toSet.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num))

theorem puncturedPlane_locallyPathConnected : LocallyPathConnectedSpace (Pl S) := V.locPath_of_charts fun p => by
  obtain ⟨r, hr, h⟩ := lmW6_ball p
  exact ⟨translationChart p 0 p.1 r h, mem_ball_self hr⟩

attribute [local instance] puncturedPlane_pathConnected puncturedPlane_locallyPathConnected

theorem exists_sec {a : ℂ} {r : ℝ} (h : ∀ s ∈ S, s ∉ ball a r) (y : UniversalCover₂ x) (hy : y.1.1 ∈ ball a r) :
    ∃ e : OpenPartialHomeomorph ℂ (UniversalCover₂ x), e.source = ball a r ∧ y ∈ e.target ∧ (∀ p, e.symm p = p.1.1) ∧
      ∀ (g : FundamentalGroup (Pl S) x), ∀ p ∈ e.target, g • p ∈ e.target → g = 1 := by
  have hU := good_ball_of_punctures_not_mem (pos_of_mem_ball hy) x h
  obtain ⟨e1, hs, ht, he⟩ := V.Good.homeo hU y hy
  let ψ := translationChart x 0 a r h
  have tg : ∀ p, p ∈ (ψ.trans e1.symm).target ↔ p ∈ V.sheet {q : Pl S | q.1 ∈ ball a r} y := by
    intro p
    rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target, hs]
    refine ⟨fun k => k.1, fun k => ⟨k, ?_⟩⟩
    show (e1 p).1 ∈ ball a r
    rw [he]; exact V.fst_mem_of_mem_sheet k
  refine ⟨ψ.trans e1.symm, ?_, (tg y).2 (V.self_mem_sheet hy), fun p => ?_, fun g p hp hg =>
    V.Good.disj hU y g ((tg p).1 hp) ((tg _).1 hg)⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, ht]
    exact (Set.inter_eq_left.2 fun w hw => ψ.map_source hw).trans (show ball (a - 0) r = ball a r by rw [sub_zero])
  · show (e1.symm.symm p).1 - 0 = p.1.1
    rw [OpenPartialHomeomorph.symm_symm, he, sub_zero]

theorem puncturedPlane_connected_and_good_cover : ConnectedSpace (Pl S) ∧ LocallyPathConnectedSpace (Pl S) ∧ ∀ p : Pl S, ∃ U, V.Good U ∧ p ∈ U :=
  ⟨inferInstance, inferInstance, lmW6_good⟩

theorem universalCover_pathConnected_locallyCompact_t2 : PathConnectedSpace (UniversalCover₂ x) ∧ LocallyCompactSpace (UniversalCover₂ x) ∧ T2Space (UniversalCover₂ x) := by
  haveI := V.universalCover_simplyConnected (x := x) lmW6_good
  refine ⟨inferInstance, ⟨fun y n hn => ?_⟩, V.universalCover_t2Space lmW6_good⟩
  obtain ⟨r, hr, hS⟩ := lmW6_ball y.1
  obtain ⟨e, es, ey, esymm, -⟩ := exists_sec hS y (mem_ball_self hr)
  have ez : e y.1.1 = y := by have := e.right_inv ey; rwa [esymm] at this
  have hz : y.1.1 ∈ e.source := es ▸ mem_ball_self hr
  have hn' : n ∈ 𝓝 (e y.1.1) := by rwa [ez]
  obtain ⟨ε, hε, hb⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem ((e.continuousAt hz).preimage_mem_nhds hn') (e.open_source.mem_nhds hz))
  refine ⟨e '' closedBall y.1.1 ε, ?_, fun _ ⟨w, hw, k⟩ => k ▸ (hb hw).1, ?_⟩
  · have := e.image_mem_nhds hz (closedBall_mem_nhds y.1.1 hε); rwa [ez] at this
  · exact (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn.mono fun w hw => (hb hw).2)

theorem lmW6_open : IsOpenMap fun y : UniversalCover₂ x => y.1.1 :=
  (S.finite_toSet.isClosed.isOpen_compl.isOpenMap_subtype_val : IsOpenMap (Subtype.val : Pl S → ℂ)).comp
    (V.universalCover_isOpenMap_fst (Z := Pl S) (x := x))

theorem lmW6_germ {f : UniversalCover₂ x → ℂ} {G H : ℂ → ℂ} {y : UniversalCover₂ x} (hG : ∀ᶠ y' in 𝓝 y, f y' = G y'.1.1)
    (hH : ∀ᶠ y' in 𝓝 y, f y' = H y'.1.1) : G =ᶠ[𝓝 y.1.1] H := by
  filter_upwards [lmW6_open.image_mem_nhds (hG.and hH)] with z hz
  obtain ⟨y', ⟨h1, h2⟩, rfl⟩ := hz
  show G y'.1.1 = H y'.1.1
  rw [← h1, h2]

theorem holomorphicAtOnCover_iff_analyticAt (e : OpenPartialHomeomorph ℂ (UniversalCover₂ x)) (he : ∀ p, e.symm p = p.1.1) {z : ℂ} (hz : z ∈ e.source)
    (f : UniversalCover₂ x → ℂ) : HolomorphicAtOnCover f (e z) ↔ AnalyticAt ℂ (fun w => f (e w)) z := by
  have hz' : (e z).1.1 = z := by rw [← he (e z)]; exact e.left_inv hz
  constructor
  · rintro ⟨g, hg, hf⟩
    rw [hz'] at hg
    refine hg.congr ?_
    filter_upwards [(e.continuousAt hz).eventually hf, e.open_source.mem_nhds hz] with w h1 h2
    rw [h1, ← he (e w), e.left_inv h2]
  · intro hA
    refine ⟨fun w => f (e w), by rwa [hz'], ?_⟩
    filter_upwards [e.open_target.mem_nhds (e.map_source hz)] with p hp
    show f p = f (e p.1.1)
    rw [← he p, e.right_inv hp]
theorem HolomorphicAtOnCover.holomorphicAtOnCover_of_analyticAt {g : ℂ → ℂ} {y : UniversalCover₂ x} (h : AnalyticAt ℂ g y.1.1) : HolomorphicAtOnCover (fun y => g y.1.1) y :=
  ⟨g, h, Eventually.of_forall fun _ => rfl⟩
theorem HolomorphicAtOnCover.congr {f g : UniversalCover₂ x → ℂ} {y} (h : HolomorphicAtOnCover f y) (e : g =ᶠ[𝓝 y] f) : HolomorphicAtOnCover g y := by
  obtain ⟨G, hG, hf⟩ := h
  exact ⟨G, hG, (e.and hf).mono fun _ k => k.1.trans k.2⟩
theorem HolomorphicAtOnCover.add {f g : UniversalCover₂ x → ℂ} {y} (h : HolomorphicAtOnCover f y) (k : HolomorphicAtOnCover g y) : HolomorphicAtOnCover (fun y => f y + g y) y := by
  obtain ⟨G, hG, hf⟩ := h; obtain ⟨H, hH, hg⟩ := k
  exact ⟨fun z => G z + H z, hG.add hH, (hf.and hg).mono fun _ e => by simp only [e.1, e.2]⟩
theorem HolomorphicAtOnCover.sub {f g : UniversalCover₂ x → ℂ} {y} (h : HolomorphicAtOnCover f y) (k : HolomorphicAtOnCover g y) : HolomorphicAtOnCover (fun y => f y - g y) y := by
  obtain ⟨G, hG, hf⟩ := h; obtain ⟨H, hH, hg⟩ := k
  exact ⟨fun z => G z - H z, hG.sub hH, (hf.and hg).mono fun _ e => by simp only [e.1, e.2]⟩
theorem HolomorphicAtOnCover.mul {f g : UniversalCover₂ x → ℂ} {y} (h : HolomorphicAtOnCover f y) (k : HolomorphicAtOnCover g y) : HolomorphicAtOnCover (fun y => f y * g y) y := by
  obtain ⟨G, hG, hf⟩ := h; obtain ⟨H, hH, hg⟩ := k
  exact ⟨fun z => G z * H z, hG.mul hH, (hf.and hg).mono fun _ e => by simp only [e.1, e.2]⟩
theorem HolomorphicAtOnCover.inv {f : UniversalCover₂ x → ℂ} {y} (h : HolomorphicAtOnCover f y) (k : f y ≠ 0) : HolomorphicAtOnCover (fun y => (f y)⁻¹) y := by
  obtain ⟨G, hG, hf⟩ := h
  have : G y.1.1 ≠ 0 := by rw [← hf.self_of_nhds]; exact k
  exact ⟨fun z => (G z)⁻¹, hG.inv this, hf.mono fun _ e => by simp only [e]⟩
theorem HolomorphicAtOnCover.sum {ι : Type} (J : Finset ι) {f : ι → UniversalCover₂ x → ℂ} {y} (h : ∀ i ∈ J, HolomorphicAtOnCover (f i) y) :
    HolomorphicAtOnCover (fun y => ∑ i ∈ J, f i y) y := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using HolomorphicAtOnCover.holomorphicAtOnCover_of_analyticAt (g := fun _ => (0 : ℂ)) (y := y) analyticAt_const
  | @insert i J hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i J)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem HolomorphicAtOnCover.tr {f : UniversalCover₂ x → ℂ} (g : FundamentalGroup (Pl S) x) {y} (h : HolomorphicAtOnCover f (g • y)) : HolomorphicAtOnCover (fun y => f (g • y)) y := by
  haveI := V.universalCover_continuousConstSMul (Z := Pl S) (x := x)
  obtain ⟨G, hG, hf⟩ := h
  exact ⟨G, hG, ((continuous_const_smul g).continuousAt (x := y)).eventually hf⟩
theorem HolomorphicAtOnCover.cont {f : UniversalCover₂ x → ℂ} {y} (h : HolomorphicAtOnCover f y) : ContinuousAt f y := by
  obtain ⟨G, hG, hf⟩ := h
  have hc : ContinuousAt (fun y' : UniversalCover₂ x => G y'.1.1) y :=
    hG.continuousAt.comp (f := fun y' : UniversalCover₂ x => y'.1.1) (continuous_subtype_val.comp V.universalCover_continuous_fst).continuousAt
  exact hc.congr (hf.mono fun _ k => k.symm)

theorem lmW6_const (c : ℂ) (y : UniversalCover₂ x) : HolomorphicAtOnCover (fun _ => c) y := HolomorphicAtOnCover.holomorphicAtOnCover_of_analyticAt (g := fun _ => c) analyticAt_const
theorem lmW6_prod {ι : Type} (J : Finset ι) {f : ι → UniversalCover₂ x → ℂ} {y} (h : ∀ i ∈ J, HolomorphicAtOnCover (f i) y) :
    HolomorphicAtOnCover (fun y => ∏ i ∈ J, f i y) y := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using lmW6_const (1 : ℂ) y
  | @insert i J hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i J)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem lmW6_det {M : UniversalCover₂ x → Matrix F F ℂ} {y} (h : ∀ a b, HolomorphicAtOnCover (fun y => M y a b) y) :
    HolomorphicAtOnCover (fun y => (M y).det) y := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact HolomorphicAtOnCover.sum _ fun σ _ => (lmW6_const _ y).mul (lmW6_prod _ fun i _ => h _ _)
theorem HolomorphicAtOnCover.holomorphicAtOnCover_matrix_inv {A : UniversalCover₂ x → Matrix F F ℂ} {y} (h : ∀ a b, HolomorphicAtOnCover (fun y => A y a b) y) (u : ∀ y, IsUnit (A y)) (a b) :
    HolomorphicAtOnCover (fun y => (A y)⁻¹ a b) y := by
  have e : ∀ y', (A y')⁻¹ a b = ((A y').det)⁻¹ * (A y').adjugate a b := by
    intro y'; rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  simp only [e]
  have hd : (A y).det ≠ 0 := ((A y).isUnit_iff_isUnit_det.1 (u y)).ne_zero
  refine (HolomorphicAtOnCover.inv (lmW6_det h) hd).mul ?_
  simp only [Matrix.adjugate_apply]
  refine lmW6_det fun i k => ?_
  by_cases hi : i = b
  · subst hi; simp only [Matrix.updateRow_self]; exact lmW6_const _ _
  · simp only [Matrix.updateRow_ne hi]; exact h _ _

theorem lmW6_lift (q : Pl S) : ∃ y : UniversalCover₂ x, y.1 = q := by
  obtain ⟨p, -, hp⟩ := V.exists_mem_sheet_of_joinedIn (U := Set.univ) (o x) (joinedIn_univ.2 (PathConnectedSpace.joined x q))
  exact ⟨p, hp⟩

theorem descend {f : UniversalCover₂ x → ℂ} (h : ∀ (g : FundamentalGroup (Pl S) x) y, f (g • y) = f y) : ∃ g : ℂ → ℂ,
    (∀ y, f y = g y.1.1) ∧ ∀ y, HolomorphicAtOnCover f y → AnalyticAt ℂ g y.1.1 := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, ∀ y, f y = g y.1.1 := by
    refine ⟨fun z => if hz : z ∈ S then 0 else f (lmW6_lift (x := x) ⟨z, hz⟩).choose, fun y => ?_⟩
    have hz : y.1.1 ∉ S := y.1.2
    simp only [dif_neg hz]
    obtain ⟨k, hk⟩ := V.universalCover_exists_smul_of_fst_eq (y := y) (y' := (lmW6_lift (x := x) ⟨y.1.1, hz⟩).choose)
      (lmW6_lift (x := x) ⟨y.1.1, hz⟩).choose_spec.symm
    rw [hk, h]
  exact ⟨g, hg, fun y ⟨G, hG, hf⟩ => hG.congr (lmW6_germ hf (Eventually.of_forall hg))⟩
theorem universalCover_exists_above_of_not_mem {z : ℂ} (h : z ∉ S) : ∃ y : UniversalCover₂ x, y.1.1 = z := by
  obtain ⟨y, hy⟩ := lmW6_lift (x := x) ⟨z, h⟩
  exact ⟨y, by rw [hy]⟩
theorem tay_eq {f : UniversalCover₂ x → ℂ} (h : Hol f) {g : ℂ → ℂ} (e : ∀ᶠ y in 𝓝 (o x), f y = g y.1.1) :
    tay f = V.tay fun w => g (x.1 + w) := by
  have eq : (h (o x)).choose =ᶠ[𝓝 x.1] g := lmW6_germ (h (o x)).choose_spec.2 e
  ext j
  rw [tay, dif_pos h]
  simp only [V.tay, PowerSeries.coeff_mk, iteratedDeriv_comp_const_add, add_zero]
  rw [eq.iteratedDeriv_eq j]

theorem lmW6_sh {G : ℂ → ℂ} {c : ℂ} (h : AnalyticAt ℂ G c) : AnalyticAt ℂ (fun w => G (c + w)) 0 := by
  have h' : AnalyticAt ℂ G (c + 0) := by rwa [add_zero]
  exact h'.comp (analyticAt_const.add analyticAt_id)
theorem taylorSeries_polynomial_eval (q : ℂ[X]) : V.tay (fun w => q.eval w) = (q : PowerSeries ℂ) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, Polynomial.coe_add]
    rw [V.tay_add ((Polynomial.differentiable p).analyticAt 0) ((Polynomial.differentiable q).analyticAt 0), hp, hq]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
    rw [V.tay_mul (φ := fun _ => a) (ψ := fun w => w ^ k) analyticAt_const (analyticAt_id.pow k),
      V.tay_const, V.tay_pow (φ := fun w => w) analyticAt_id k, V.tay_id]
theorem lmW6_vsub {φ ψ : ℂ → ℂ} (h : AnalyticAt ℂ φ 0) (k : AnalyticAt ℂ ψ 0) :
    V.tay (fun w => φ w - ψ w) = V.tay φ - V.tay ψ := by
  have k' : AnalyticAt ℂ (fun w => (-1 : ℂ) * ψ w) 0 := analyticAt_const.mul k
  have e : (fun w => φ w - ψ w) = fun w => φ w + (-1 : ℂ) * ψ w := by funext w; ring
  rw [e, V.tay_add h k', V.tay_mul (φ := fun _ => (-1 : ℂ)) analyticAt_const k, V.tay_const]
  simp [sub_eq_add_neg]
theorem tay_pol (p : ℂ[X]) : tay (fun y : UniversalCover₂ x => p.eval y.1.1) = (taylor x.1 p : ℂ[X]) := by
  rw [tay_eq (g := fun w => p.eval w) (fun y => HolomorphicAtOnCover.holomorphicAtOnCover_of_analyticAt ((Polynomial.differentiable p).analyticAt _))
    (Eventually.of_forall fun _ => rfl)]
  have e : (fun w => p.eval (x.1 + w)) = fun w => (taylor x.1 p).eval w := by
    funext w; rw [Polynomial.taylor_eval, add_comm]
  rw [e, taylorSeries_polynomial_eval]
theorem tay_add {f g : UniversalCover₂ x → ℂ} (h : Hol f) (k : Hol g) : tay (fun y => f y + g y) = tay f + tay g := by
  obtain ⟨F, hF, ef⟩ := h (o x); obtain ⟨G, hG, eg⟩ := k (o x)
  have hs : Hol fun y => f y + g y := by intro y; exact HolomorphicAtOnCover.add (h y) (k y)
  rw [tay_eq hs (g := fun z => F z + G z) ((ef.and eg).mono fun _ e => by simp only [e.1, e.2]), tay_eq h ef, tay_eq k eg]
  exact V.tay_add (lmW6_sh hF) (lmW6_sh hG)
theorem tay_sub {f g : UniversalCover₂ x → ℂ} (h : Hol f) (k : Hol g) : tay (fun y => f y - g y) = tay f - tay g := by
  obtain ⟨F, hF, ef⟩ := h (o x); obtain ⟨G, hG, eg⟩ := k (o x)
  have hs : Hol fun y => f y - g y := by intro y; exact HolomorphicAtOnCover.sub (h y) (k y)
  rw [tay_eq hs (g := fun z => F z - G z) ((ef.and eg).mono fun _ e => by simp only [e.1, e.2]), tay_eq h ef, tay_eq k eg]
  exact lmW6_vsub (lmW6_sh hF) (lmW6_sh hG)
theorem tay_mul {f g : UniversalCover₂ x → ℂ} (h : Hol f) (k : Hol g) : tay (fun y => f y * g y) = tay f * tay g := by
  obtain ⟨F, hF, ef⟩ := h (o x); obtain ⟨G, hG, eg⟩ := k (o x)
  have hs : Hol fun y => f y * g y := by intro y; exact HolomorphicAtOnCover.mul (h y) (k y)
  rw [tay_eq hs (g := fun z => F z * G z) ((ef.and eg).mono fun _ e => by simp only [e.1, e.2]), tay_eq h ef, tay_eq k eg]
  exact V.tay_mul (lmW6_sh hF) (lmW6_sh hG)
theorem tay_const (c : ℂ) : tay (fun _ : UniversalCover₂ x => c) = .C c := by
  rw [tay_eq (g := fun _ => c) (fun y => lmW6_const c y) (Eventually.of_forall fun _ => rfl)]
  exact V.tay_const c
theorem tay_sum {ι : Type} (J : Finset ι) {f : ι → UniversalCover₂ x → ℂ} (h : ∀ i ∈ J, Hol (f i)) :
    tay (fun y => ∑ i ∈ J, f i y) = ∑ i ∈ J, tay (f i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [tay_const, map_zero]
  | @insert i J hi ih =>
    have hJ : ∀ j ∈ J, Hol (f j) := fun j hj => h j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [tay_add (h i (Finset.mem_insert_self i J)) (fun y => HolomorphicAtOnCover.sum J fun j hj => hJ j hj y), ih hJ]
theorem tay_dvd {f g : UniversalCover₂ x → ℂ} (h : Hol f) (k : HolomorphicAtOnCover g (o x)) {D : ℕ}
    (e : ∀ᶠ y in 𝓝 (o x), f y = (y.1.1 - x.1) ^ D * g y) : PowerSeries.X ^ D ∣ tay f := by
  obtain ⟨F, hF, ef⟩ := h (o x)
  obtain ⟨G, hG, eg⟩ := k
  replace hF : AnalyticAt ℂ F x.1 := hF
  replace hG : AnalyticAt ℂ G x.1 := hG
  rw [tay_eq h ef, PowerSeries.X_pow_dvd_iff]
  refine (V.tay_dvd (lmW6_sh hF) D).2 ⟨fun w => G (x.1 + w), lmW6_sh hG, ?_⟩
  have e2 : ∀ᶠ y in 𝓝 (o x), f y = (fun z => (z - x.1) ^ D * G z) y.1.1 :=
    (e.and eg).mono fun _ k => by rw [k.1, k.2]
  have ht : Tendsto (fun w => x.1 + w) (𝓝 0) (𝓝 x.1) := (continuous_const.add continuous_id).tendsto' 0 x.1 (by simp)
  have g2 : F =ᶠ[𝓝 x.1] fun z => (z - x.1) ^ D * G z := lmW6_germ (H := fun z => (z - x.1) ^ D * G z) ef e2
  filter_upwards [ht.eventually g2] with w hw
  rw [hw]; show (x.1 + w - x.1) ^ D * G (x.1 + w) = _; rw [add_sub_cancel_left]
theorem tay_le (x : Pl S) : ∃ (Z : Set (UniversalCover₂ x)) (C : ℝ), IsCompact Z ∧ 0 ≤ C ∧ ∀ (f : UniversalCover₂ x → ℂ) (B : ℝ), Hol f →
    (∀ y ∈ Z, ‖f y‖ ≤ B) → ∀ j : ℕ, ‖PowerSeries.coeff j (tay f)‖ ≤ B * Real.exp (C * j) := by
  obtain ⟨r, hr, hS⟩ := lmW6_ball x
  obtain ⟨e, es, ey, esymm, -⟩ := exists_sec hS (o x) (mem_ball_self hr)
  set R := min 1 (r / 2)
  have hR : 0 < R := lt_min one_pos (half_pos hr)
  have hsub : closedBall x.1 R ⊆ e.source :=
    es ▸ closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hr))
  have hx : x.1 ∈ e.source := hsub (mem_closedBall_self hR.le)
  have ex : e x.1 = o x := by have := e.right_inv ey; rwa [esymm] at this
  refine ⟨e '' closedBall x.1 R, Real.log R⁻¹, (isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn.mono hsub), Real.log_nonneg ((one_le_inv₀ hR).2 (min_le_left _ _)), ?_⟩
  intro f B hf hB j
  have t : Tendsto e (𝓝 x.1) (𝓝 (o x)) := ex ▸ e.continuousAt hx
  have eq : (hf (o x)).choose =ᶠ[𝓝 x.1] fun w => f (e w) := by
    filter_upwards [t.eventually (hf (o x)).choose_spec.2, e.open_source.mem_nhds hx] with w h1 h2
    rw [h1, ← esymm (e w), e.left_inv h2]
  have c := V.tay_cauchy' hR (fun w hw => (holomorphicAtOnCover_iff_analyticAt e esymm (hsub hw) f).1 (hf (e w)))
    (fun w hw => hB _ ⟨w, hw, rfl⟩) j
  have ee : Real.exp (Real.log R⁻¹ * j) = (R ^ j)⁻¹ := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (inv_pos.2 hR), inv_pow]
  rw [tay, dif_pos hf, PowerSeries.coeff_mk, eq.iteratedDeriv_eq j, ee, ← div_eq_mul_inv]
  exact c

end MumfordTateTateForms.Q
