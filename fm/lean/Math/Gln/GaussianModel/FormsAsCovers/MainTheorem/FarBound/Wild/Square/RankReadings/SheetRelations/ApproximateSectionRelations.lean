import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ThetaUnits.ApproximateSectionRelations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.SheetRelations.ComplementarySections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.SheetRelations.VaryingPolytope

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting.Data
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Far.Halves.Kept Join
open Grand.Variety (emb late)
open Diagonal (Native)
open Diagonal.Seeds (twice twice_mk)
open Diagonal.True (subset_field)
open FormsAsCovers.Blur.True (thetas)
open Bridge (span₀)
open scoped ENNReal NNReal Pointwise Grand.Volume
variable {P I M : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Polytopes.Ready L n}
  (D : Data X c)

local notation "𝕊" => Op (Sht (matrices L) n)
local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

theorem order_eq {ψ : Exponent n} {φ} (e : (c.γ 0).1 + ψ.val = φ) : D.order ψ = D.pole φ := by
  ext; simp [pole, Moving.order, ← e, c.terms]

theorem x_mem (ψ : D.outline.E) : IsConvex (D.order ψ) ∧ D.slow.self.embed (D.outline.x D.o ψ) ∈ D.slow.self.secs (D.order ψ) := by
  obtain ⟨m, φ, x, e⟩ := (D.chart_x ψ).exists
  replace x := x 1
  rw [one_smul, one_smul] at x
  exact e ▸ x ▸ ⟨Divisors.unit_mem (D.slow.unit m φ), Far.Halves.scalar_mem (X := D.slow) φ⟩

theorem exists_tilt (κ k g) : ∃ ψ : D.outline.E, D.order ψ = D.tilt κ k g := by
  obtain ⟨⟨φ, a, x⟩, ψ, b, y⟩ := And.intro (D.terms 1 k) (D.terms g 0)
  rw [OneMemClass.coe_one, one_smul] at x
  refine ⟨⟨κ • φ - ψ, sub_mem (D.outline.E.smul_mem κ a) b⟩, ?_⟩
  dsimp only
  rw [map_sub, map_rat_smul, D.order_eq x, D.order_eq y, ← Rat.cast_smul_eq_qsmul ℝ]

variable {D} in
theorem bounds {U R κ} {γ : ℝ} {t : ℚ} (cv : IsConvex U) (margin : D.HasMargin U R κ) (pos : 0 ≤ t) (γ0 : 0 < γ) (g : c.𝔾) : ∃ 𝓜, X.self.embed '' 𝓜 ⊆ D.aside ((t + γ) • R) ∧
    D.outline.shape.Exceeds (c := c.toSetup) D.sub D.o atTop (fun k => (t : ℝ) • (U + D.tilt κ k g)) t 𝓜 (range ((D.slow.chart D.below.stage).x <| D.below.exp ·)) ⟨_, c.stable g (c.γ 0)⟩ := by
  classical
  obtain ⟨⟨b, ⟨b0, b1⟩, m, low⟩, ψ, mem, eq⟩ := And.intro margin.low (D.terms g 0)
  obtain ⟨s, theta, hodge⟩ := D.hodge b⁻¹ ((one_lt_inv₀ b0).2 b1)
  let v : D.outline.E →+ P → ℝ := D.order.comp D.outline.E.subtype.toAddMonoidHom
  have t0 : (0 : ℝ) ≤ t := mod_cast pos
  have le (s : Finset D.outline.E) {A} : span₀ v s ≤ A ↔ 0 ≤ A ∧ ∀ φ ∈ s, v φ ≤ A := Finset.fold_op_rel_iff_and (r := fun a b : P → ℝ => b ≤ a) sup_le_iff
  have shift : span₀ v s ≤ span₀ v ((insert 0 s).image (· - ⟨ψ, mem⟩)) + D.pole (g.1 • (c.γ 0).1) := by
    simpa only [le, Finset.forall_mem_image, Finset.forall_mem_insert, map_sub, map_zero, sub_le_iff_le_add, ← D.order_eq eq] using!
      ((le ((insert 0 s).image (· - ⟨ψ, mem⟩))).1 le_rfl).2
  obtain ⟨A, convex, large, rfl⟩ := margin.other
  obtain ⟨Q, 𝓜, other, central, above, aside⟩ := isSpanned large margin.rich convex t0 (lt_add_of_pos_right _ γ0)
  refine ⟨𝓜, aside, fun k => Divisors.smul_mem t0 (Divisors.add_mem cv ((D.exists_tilt κ k g).elim fun φ e => e ▸ (D.x_mem φ).1)), pos,
    union_subset central (range_subset_iff.2 fun φ => ⟨subset_field _ (.inl (.inl (D.below.le ⟨_, D.below.maps.x φ⟩))), ((D.slow.chart _).smul_x · _)⟩), _, _, ?low, monomials_base D.below,
    fun k => .add ((monomials_span (X := D.slow) (D.outline.x D.o) v (D.x_mem · |>.1) (D.x_mem · |>.2) ((insert 0 s).image (· - ⟨ψ, mem⟩)) pos
      ((Blur.True.convex_thetas.translate_preimage_right (g.1 • (c.γ 0).1)).linear_preimage (c.V.subtype ∘ₗ (into (c := c.toSetup) D.sub).toRatLinearMap))
      (insert_subset (by simpa using Polytopes.smul_mem_thetas (Blur.True.absDet_special _ (c.le g.2)) (c.mem 0)) (Finset.forall_mem_image.2 fun φ i => ?_))).mono (image_mono ?secs)) (other k)⟩
  case secs =>
    rintro _ ⟨ψ, m, rfl⟩
    exact c.M.X.tower.scalar_mem (a := Blur.True.real fun _ => t) (c := fun _ => c.M.x _) (.of_forall fun _ => (Blur.True.approx_rat ..).symm ▸
      (c.M.scalars pos).ge ⟨_, ⟨⟨_, c.stable g (c.γ 0)⟩ + into (c := c.toSetup) D.sub ψ, m, by simp only [smul_add, map_rat_smul (into _)]⟩, rfl⟩)
  swap
  · refine mem_of_eq_of_mem (s := thetas n) (show g.1 • (c.γ 0).1 + (φ.1.val - ψ.val) = (c.γ 0).1 + φ.1.val by rw [← eq]; abel) ?_
    obtain rfl | i := Finset.mem_insert.1 i; exacts [by simpa using c.mem 0, theta φ i]
  refine ((((low.add ((((hodge m).base (D.slight D.comes_legs) (fun p => Polytopes.legs_nonneg D.χ (D.pr p)) D.footed.size_nonneg).smul b0.le).late _)).smul t0).add above).base D.box
    D.footed.size_nonneg D.below.Z_nonneg).mono (.of_forall fun k p => le_max_of_le_left ?_)
  have := mul_le_mul_of_nonneg_left (shift p) t0
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ b0.ne'] at this ⊢
  change _ ≤ _ - (t * (_ + span₀ v s p) + _)
  linarith!

variable {D} in
theorem Keeps.centred {R γ g 𝓐 e₀} {l : Filter I} {A φ term δ B 𝓢 Φ} (h : D.Keeps (A := A) R γ g 𝓐 e₀ l φ term δ B 𝓢 Φ) {U W : ∀ i, (A i).Sub} {i s} (t) (k : U i ≤ (W i).comap ((A i).y s)) :
    centred (c := c.toSetup) D.hosts.fn g φ t U i ≤ (centred (c := c.toSetup) D.hosts.fn g φ t W i).comap ((A i).y s) := by
  have central (p : c.M.X.F →ₒ X.self.Fn) (b) : Commute (p (letter (c := c.toSetup) (-t) 1)) b :=
    (Apart.of_fixed fun g => by simp only [letter, map_one, mul_one, ← map_smul p, (c.M.scalar _).2 g]).commute
  rintro _ ⟨ξ, m, rfl⟩
  refine ⟨_, k m, ?_⟩
  rw [h.acts]
  exact DFunLike.congr_fun ((Commute.prod (x := (_, _)) (y := (_, _)) (central (D.hosts.fn.comp (c.M.acts.hom g)) _) (central _ _)).map (φ i)).eq ξ

theorem label_surjective (g) : Function.Surjective (twice (D.label g)) := Summit.mk₂_surjective.forall.2 fun z =>
  ⟨Summit.mk₂ (D.label g⁻¹ <| z ·), (twice_mk ..).trans (congrArg _ (funext fun p =>
    DFunLike.congr_fun ((D.label_mul g g⁻¹).symm.trans (by rw [mul_inv_cancel, D.label_one]) : _ = OpHom.id _) (z p)))⟩

variable {D} [NeZero d] {𝒱 : Filter M} {l : Filter I} {g : M → c.𝔾} {g₁ : Blur.Diagonal.Label n} {𝓐 : M → Finset (Op (Sht (matrices L) n))} {A : M × I → Native D.slow}
  {φ : ∀ i, X.self.Fn × X.self.Fn →+* Module.End (A i).R (A i).N} {term : I → ℕ} {e₀ κ r t : ℚ} {δ B : ℝ≥0} {𝓢 : Finset ℚ} {Φ : ℚ → ℚ → Bool → ∀ i, (A i).Sub} {U R : P → ℝ} {γ : ℝ}

set_option maxHeartbeats 1600000 in
theorem within (keeps : ∀ m, D.Keeps R γ (g m) (𝓐 m) e₀ l (A := (A ⟨m, ·⟩)) (φ ⟨m, ·⟩) term δ B 𝓢 (Φ · · · ⟨m, ·⟩)) (γ0 : 0 < γ) (e0 : 0 < e₀) (δ0 : δ ≠ 0)
    (runs : Tendsto term l late) (all : Tendsto 𝓐 𝒱 atTop) (lim : Tendsto (g · |>.1) 𝒱 (𝓝 g₁.1)) (cv : IsConvex U) (margin : D.HasMargin U R κ) (mr : r ∈ 𝓢) (mt : t ∈ 𝓢) (le : r ≤ t)
    {ε : ℝ} (pos : 0 < ε) : ∀ᶠ m in 𝒱, ∀ᶠ k in atTop, ∀ᶠ a in (D.slow.self.nearby (((t - r : ℚ) : ℝ) • (U + D.tilt κ k (g m)))).comap D.slow.self.embed,
      a ∈ D.outline.shape.rest D.o → ∀ᶠ i in 𝒱.curry l, letI W t := Far.Halves.Kept.centred (c := c.toSetup) D.hosts.fn (g i.1) φ t (Φ t t false) i
        Compare.Within (A i) ε (9 * δ) ((W r).map ((A i).y (D.slow.self.embed a))) (W t) := by
  let _ := D.hosts.consts
  obtain ⟨θ, sways⟩ := D.sways
  have close := (((lim.comp tendsto_snd).inv.mul (lim.comp (tendsto_fst (g := 𝒱)))).mono_right (congrArg 𝓝 (inv_mul_cancel g₁.1)).le).eventually
    ((sways.isClose (half_pos e0) (t - r)).and (sways.isClose (half_pos e0) (t - t)))
  filter_upwards [close.curry] with m close
  let W (t ρ b i) := Far.Halves.Kept.centred (c := c.toSetup) D.hosts.fn (g (Prod.fst i)) φ t (Φ t ρ b) i
  have near (a : 𝕊) : ∀ᶠ m in 𝒱, ∃ x ∈ 𝓐 m, ‖onShtukas (c := c.toSetup) (g m)⁻¹ a - x‖ ≤ e₀ := by
    have : Tendsto (fun m => (⟨_, Blur.True.special_le (c.le (g m)⁻¹.2), Blur.True.absDet_special _ (c.le (g m)⁻¹.2)⟩ : Blur.Diagonal.Label n)) 𝒱 (𝓝 g₁⁻¹) := tendsto_subtype_rng.2 lim.inv
    filter_upwards [this.eventually (Blur.Diagonal.eventually_translate g₁⁻¹ a (Rat.cast_pos.2 e0)), all.eventually_ge_atTop {Blur.Diagonal.translate g₁⁻¹ a}] with m k i
    exact ⟨_, Finset.singleton_subset_iff.1 i, (norm_sub_rev ..).trans_le k⟩
  have follow {r} (mr : r ∈ 𝓢) (le : r ≤ t) (k : ∀ᶠ m' in 𝒱, IsClose (c := c.toSetup) ⟨_, c.stable (g m) (c.γ 0)⟩ (e₀ / 2) (t - r) (g m')⁻¹) {ρ} (mρ : ρ ∈ 𝓢) (b) :
      Follows c.toSetup (D.outline.shape.f D.o) (𝒱.curry l) A δ (t - r) (W r ρ b) (W t ρ b) ⟨_, c.stable (g m) (c.γ 0)⟩ :=
    follows (X := D.slow) (X' := X) (p := fun g => twice (D.label (D.lift g⁻¹))) (p' := .id _) D.hosts.holds
      (fun a ⟨k, e⟩ => mem_of_eq_of_mem (congrArg X.self.embed ((D.hom_emb a).trans e.symm)) ⟨_, X.self.const_mem_sec fun _ => UltraPower.diag late k,
        (Summit.Model.Over.fn_const ..).trans (X.self.full.change.const k).symm⟩)
      (.of_forall fun m => (keeps m).ratios r mr t mt le ρ mρ b) e0 runs k near (D.outline.shape.below D.o) (fun _ => D.label_surjective _) Function.surjective_id (fun i => (keeps i.1).acts i.2)
      fun g a => ⟨congrArg X.self.embed (D.hom_emb a).symm, (twice_mk _ fun _ => _).trans (congrArg X.self.embed ((congrArg _ (D.hom_emb a).symm).trans (D.label_emb g⁻¹ a)))⟩
  have row {r} (mr : r ∈ 𝓢) (b) : cond b t r ∈ 𝓢 := b.rec mr mt
  have steps {x r 𝔅} (mx : x ∈ 𝓢) (mr : r ∈ 𝓢) (le : r ≤ t) (sub : 𝔅 ⊆ (D.aside ((t - r + γ : ℝ) • R) : Set X.self.Fn)) : Steps (𝒱.curry l) A 𝔅 fun b => W x (cond b t r) b := by
    refine ⟨fun b i k => (keeps i.1).centred (U := (Φ x _ b ⟨i.1, ·⟩)) (W := (Φ x _ b ⟨i.1, ·⟩)) x ((keeps i.1).full x mx _ (row mr b) b i.2 k), fun π s i => ?_⟩
    obtain ⟨u, comes, mem⟩ := aside_shared π (sub i)
    have fixed (g) : twice (D.label g) (π • s) = π • s := let ⟨z, m, e⟩ := mem.2; e ▸ (twice_mk ..).trans (congrArg _ (funext fun p => D.label_base g _ (m p)))
    exact eventually_curry_iff.2 (.of_forall fun m => ((keeps m).steps x mx r mr t mt le u comes _ mem).mono fun i k =>
      (keeps m).centred (U := (Φ x r false ⟨m, ·⟩)) (W := (Φ x t true ⟨m, ·⟩)) x (by rwa [(keeps m).acts, fixed]))
  obtain ⟨⟨𝓜, aside, bounds⟩, _, -, large, eq⟩ := And.intro (D.bounds cv margin (sub_nonneg.2 le) (half_pos γ0) (g m)) margin.other
  have den := (mul_aside (F := γ • R) D.base_scalars (aside_mono (smul_le_smul_of_nonneg_right (half_le_self γ0.le)
    (eq ▸ Finset.sum_nonneg fun i _ => (large.nonneg <| D.projectionDatum i ·))))).trans (aside_mono (F := (t - t + γ : ℝ) • R) (by simp))
  refine bounds.within (U := W r r false) (W := W t t false) (W' := W t t true) (m := B) D.absorbs (List.nodup_cons.2 ⟨by simp, Finset.nodup_toList _⟩) (by simp [em])
    (eq ▸ clears large (half_pos γ0) : D.outline.shape.Clears ({D.o}ᶜ : Finset _).toList (D.aside ((γ / 2) • R) : Set X.self.Fn))
    (ENNReal.coe_ne_zero.2 δ0) ENNReal.coe_ne_top ?_ ⟨fun b => W t (cond b t t) b, fun b => W t (cond b t t) b, rfl, rfl, steps mt mt le_rfl den, steps mt mt le_rfl den, fun b =>
      sub_self t ▸ follow mt le_rfl (close.mono fun _ k => k.2 _ _ rfl) (row mt b) b⟩
    (eventually_curry_iff.2 (.of_forall fun m => ((keeps m).near t mt).mono fun i k => ⟨?_, (QuaternionForms.Gauge.map_le ..).trans k.2⟩)) pos
  · have sub := (mul_aside (F := (γ / 2) • R) ((image_mul X.self.embed).trans_subset (mul_aside aside D.base_scalars)) subset_rfl).trans
      (aside_mono (F := (t - r + γ : ℝ) • R) (le_of_eq (by push_cast; module)))
    exact ⟨fun b => W r (cond b t r) b, fun b => W t (cond b t r) b, rfl, rfl, steps mr mr le sub, steps mt mr le sub, fun b => follow mr le (close.mono fun _ k => k.1 _ _ rfl) (row mr b) b⟩
  exact (QuaternionForms.Gauge.anti_right _ (Submodule.map_bot _).le).trans ((QuaternionForms.Gauge.map_le ..).trans k.1)

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting.Data
