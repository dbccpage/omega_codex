import Gln.GaussianModel.Arakelov.Places.PascalTripodHeight
import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.Foundations.Orbits.IndependentConditions

noncomputable section
namespace Arakelov.Places
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology MeasureTheory

theorem tendsto_full {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ] {c : Curve L .line} (x : c.Valued Ω)
    (free : ∀ u ∈ c.periods x, Flow.line.pos u = 0) (f : Mat ι κ) {X : L.Sub ι} (e : c.Expr X) (off : On c.σ.sitesᶜ X) (full : X.map f = ⊤) {ε} (pos : 0 < ε) :
    ∀ᶠ t in atBot, exc ⊤ ((x (c.tr (Flow.line.real t) X)).map f) < 2 * ε := by
  obtain ⟨r, δ, δ0, land⟩ := c.high_translates e off one_pos pos
  let B := Metric.closedBall (1 : Flow.line) (δ / 2)
  have compact : IsCompact B := isCompact_closedBall ..
  have μ0 : 0 < volume.real B := ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ (half_pos δ0)).ne' compact.measure_ne_top
  have profile := Orbits.isProfile_bar zero_le_one compact
  specialize land (Flow.line.real r) (by simp) B compact.measurableSet (Metric.closedBall_subset_ball (half_lt_self δ0))
  obtain ⟨R, bound⟩ := compact.exists_bound_of_continuousOn Flow.line.continuous_pos.continuousOn
  have alg := c.alg_tr (Flow.line.real r) (c.alg_of_expr e)
  obtain ⟨C, roch⟩ : ∃ C, ∀ k, exc ⊤ ((c.σ.Γ k (Sheaf.sheaf (c.tr (Flow.line.real r) X))).map (f.right (Fin k))) ≤ C := ⟨Sheaf.H1 ⊥ (Sheaf.sheaf (c.tr (Flow.line.real r) X)) 0, fun k => by
    have := c.σ.generation f (k := k) (c.σ.dom_sheaf (c.reg_of_alg alg) (c.on_tr _ off)) le_rfl (Nat.cast_nonneg k) le_rfl
    rw [Sheaf.sat_sheaf (c.isBundle_of_expr (c.expr_tr _ e)), ← PHom.map_map _ _ (c.alg_of_expr e), full] at this
    simp [excess_of_ge₂ le_top] at this ⊢; linarith⟩
  by_contra! bad
  obtain ⟨t, big, far⟩ := exists_seq_of_forall_finset_exists (fun t => 2 * ε ≤ exc ⊤ ((x (c.tr (Flow.line.real t) X)).map f)) (fun s t => t < s - 2 * R)
    fun s _ => (bad.and_eventually (s.eventually_all.2 fun _ _ => eventually_lt_atBot _)).exists
  obtain ⟨n, many⟩ := exists_nat_gt (C / (ε * volume.real B))
  let z (i : Fin n) := (Flow.line.real r)⁻¹ * Flow.line.real (t i)
  have chinese := c.tendsto_corank (x := fun _ => x) (D := fun i => c.graph (Flow.line.shift (z i) (Orbits.bar 1 B))) (S := fun i => (· * z i) '' B) (by simp)
    (fun _ => compact.image (by fun_prop)) (fun i => c.pureOn_graph (profile.shift _) fun s m => ⟨s * (z i)⁻¹, Set.mem_of_indicator_ne_zero (f := fun _ => (1 : ℝ)) m, by simp⟩) <| by
      rintro i j ne _ ⟨s, m, rfl⟩ _ ⟨s', m', rfl⟩ h
      have := free _ (c.meet_self.1 h); have a := abs_le.1 (bound s m); have b := abs_le.1 (bound s' m')
      simp [z] at this
      obtain l | l := ne.lt_or_gt <;> linarith [far _ _ l]
  simp only [c.mass_graph (profile.shift _), Flow.integral_shift, Orbits.integral_bar compact.measurableSet, one_mul] at chinese
  refine many.not_ge ((le_div_iff₀ (by positivity)).2 ((ge_of_tendsto ((((tendsto_const_nhds (x := ∑ _ : Fin n, volume.real B)).sub chinese).const_mul (Nat.card κ : ℝ)).const_add C) ?_).trans (by simp)))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (volume.real B)] with k wide
  let N i := x (c.K k (Flow.line.shift (z i) (Orbits.bar 1 B))); let V (i : Fin n) := (x (c.tr (Flow.line.real (t i)) X)).map f
  have const := c.σ.const_Γ k (Sheaf.sheaf (c.tr (Flow.line.real r) X))
  specialize land k; specialize roch k; generalize c.σ.Γ k (Sheaf.sheaf (c.tr (Flow.line.real r) X)) = Γ at const land roch
  have near i : exc ((x Γ).map (f.right (Fin k))) ((N i).left κ ⊔ (V i).right (Fin k)) ≤ ε * volume.real B := by
    have a := c.alg_K k (Orbits.bar 1 B); have b := c.alg_tr (Flow.line.real (t i)) (c.alg_of_expr e)
    rw [← Orbits.bar, ← (c.tr (z i)).exc_apply_apply (c.alg_of_const const) (by in_class), c.tr_const const, PHom.map_sup _ (c.Alg.left a) (c.Alg.right alg), PHom.map_left _ a,
      PHom.map_right _ alg, ← c.K_shift profile, c.tr_tr, mul_inv_cancel_left] at land
    replace land := (x.exc_point_le₂ (c.alg_of_const const) (c.Alg.sup (c.Alg.left (c.alg_K _ _)) (c.Alg.right b))).trans land
    rw [x.map_left_sup_right (c.alg_K _ _) b (On.indep_compl (c.on_K _ _) (c.on_tr _ off))] at land
    refine (excess_mono₃ le_rfl ?_).trans ((excess_map_le₃ (f.right _) ..).trans land)
    rw [Lin.Sub.map_sup]
    refine sup_le_sup (Lin.Sub.map_le_iff.2 fun y m => mem_left.2 fun j => ?_) (Lin.Sub.map_le_iff.2 fun y m => mem_right.2 fun j => ⟨_, mem_right.1 m j, by simp⟩)
    convert mem_group.1 (f.app (fun l => (⟨_, mem_left.1 m l⟩ : (N i).group)) j).2 using 1
    ext a; simpa using f.app_natural ((Pi.evalAddMonoidHom _ a).comp (N i).group.subtype) (fun l => ⟨_, mem_left.1 m l⟩) j
  have size i : exc ((N i).left κ ⊔ (V i).right (Fin k)) ((N i).left κ) ≤ volume.real B * (Nat.card κ - 2 * ε) := by
    have := big i
    rw [excess_of_ge₂ le_top, rk_top] at this
    rw [excess_of_ge₂ le_sup_left, rk_left_sup_right (On.indep_compl (x.on (c.alg_K _ _) (c.on_K _ _)) (Class.map _ (x.on (c.alg_tr _ (c.alg_of_expr e)) (c.on_tr _ off)))), rk_left,
      x.rk_eq (c.alg_K _ _), c.rk_K (profile.shift _), Flow.integral_shift, Orbits.integral_bar compact.measurableSet, one_mul, max_eq_left (sub_nonneg.2 wide), Nat.card_fin]
    nlinarith
  have a := (excess_inter_le_sum ..).trans (Finset.sum_le_sum fun i _ => near i); have b := (excess_inter_le_sum ..).trans (Finset.sum_le_sum fun i _ => size i)
  have top : exc ⊤ (inter fun _ : Fin n => (x Γ).map (f.right (Fin k))) ≤ C := (excess_mono₃ le_rfl fun _ m => mem_inter.2 fun _ => m).trans
    (by rwa [← x.map_map _ const, excess_of_ge₂ le_top, x.rk_eq (c.Alg.map (c.alg_of_const const)), rk_top, ← rk_top (L := L), ← excess_of_ge₂ le_top])
  have := (excess_triangle₄ ..).trans (add_le_add top ((excess_triangle₄ ..).trans (add_le_add a b)))
  rw [show inter (fun i => (N i).left κ) = (inter N).left κ by ext; simp; exact forall_comm, excess_of_ge₂ le_top] at this
  change _ ≤ C + Nat.card κ * (_ - Fibres.corank (inter N))
  simp [Fibres.corank] at this ⊢; linarith

theorem exists_copies {L L' : Lin} [World L] [World L'] (φ : Ext L L') [φ.copies.NeBot] : ∃ (I : Type) (𝒰 : Ultrafilter I) (c : I → Copy L' L),
    ∀ {ι : Type} [Finite ι] (Y : L'.Sub ι) (X : L.Sub ι), ∀ᶠ i in 𝒰, (c i).dom Y ∧ c i (φ X) = X := by
  classical
  choose c h using fun s : Finset (Σ n, L'.Sub (Fin n) × L.Sub (Fin n)) => (s.eventually_all.2 fun p _ => (φ.eventually_dom p.2.1).and ((φ.eventually_dom (φ p.2.2)).and (φ.eventually_fix p.2.2))).exists
  refine ⟨_, .of atTop, c, fun {ι} _ Y X => Ultrafilter.of_le _ ?_⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have back {L : Lin} (X : L.Sub ι) : (X.reindex e).reindex e.symm = X := by ext; simp
  filter_upwards [eventually_ge_atTop {⟨n, Y.reindex e, X.reindex e⟩}] with s m
  obtain ⟨a, b, k⟩ := h s _ (Finset.singleton_subset_iff.1 m)
  exact ⟨back Y ▸ Class.reindex _ a, by rw [← back X, reindex, Hom.map_comap, PHom.map_comap _ _ b, k]⟩

open GaussianVarieties GaussianVarieties.Pascal Setting Ground
open Maass (ulim HasLim FieldUltrapower)
variable [Ground] {ι κ : Type} [Finite ι] [Finite κ] {v : L.Place} {X Y : L.Sub ι}

variable (v) in
def periods : AddSubgroup ℝ where
  carrier := {t | ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, Θ.field X → val v (flow t X) = val v X}
  zero_mem' _ _ _ m := by rw [flow_zero m]
  add_mem' h k _ _ _ m := by rw [← flow_flow _ _ m, k (flow_mem _ m), h m]
  neg_mem' {t} h _ _ _ m := by rw [← h (flow_mem _ m), flow_flow _ _ m, neg_add_cancel, flow_zero m]

theorem cover_act (z) (x : Θ.field X) : Θ.cover.act z X = flow (Flow.line.pos z) X := by
  have : Θ.field ≤ (Θ.cover.act z).equalizer (flow (Flow.line.pos z)) := fieldOf_le.2
    ⟨fun _ _ _ n => PartialFieldEmb.equalizer_apply.2 ⟨⟨Θ.constants_le n, constants_le n⟩, (Θ.cover.act.const z n).trans (flow_neutral _ n).symm⟩,
      fun t => PartialFieldEmb.equalizer_apply.2 ⟨⟨Θ.mem t, galExt.le (Θ.mem t)⟩, (Θ.cover.act_theta z t).trans (flow_theta ..).symm⟩⟩
  exact (PartialFieldEmb.equalizer_apply.1 (this x)).2

theorem hasLim_flow (x : Kbar X) : HasLim fun t => val v (flow t X) := let ⟨_, c, o⟩ := exists_on X; .of_on c fun t => on_val v ((flow t).on x o)

theorem tendsto_generic (free : periods v = ⊥) (f : Mat ι κ) (x : Θ.field X) : Tendsto (fun t => rk ((val v (flow t X)).map f)) atBot (𝓝 (rk (X.map f))) := by
  classical
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out Θ.cover
  have := R.ext.neBot_copies R.keeps R.swaps
  obtain ⟨I, 𝒰, c, fix⟩ := exists_copies R.ext
  have dom {ι : Type} [Finite ι] (Y : L'.Sub ι) := (fix Y ⊥).mono fun _ => And.left
  let y {ι : Type} [Finite ι] (Y : L'.Sub ι) (i : I) := if (c i).dom Y then val v (c i Y) else ⊥
  have move {ι : Type} [Finite ι] (g) (Y : L'.Sub ι) : y (perm g Y) = fun i => perm g (y Y i) := funext fun i => by
    have : (c i).dom (perm g Y) ↔ (c i).dom Y := ⟨fun h => by simpa using (c i).dom_perm g⁻¹ h, (c i).dom_perm g⟩
    by_cases h : (c i).dom Y <;> simp [y, this, h, (c i).map_perm, val_perm]
  have {ι : Type} [Finite ι] (Y : L'.Sub ι) : HasLim (y Y) :=
    let ⟨S, c, h⟩ := Sited.exists_fixed Y; .of_on c fun i => ⟨S, le_rfl, c, fun g e => by rw [← congrFun (move g Y) i, h g e]⟩
  let p : R.base.Valued (FieldUltrapower 𝒰 (Fib v)) :=
    { toFun Y := ulim 𝒰 (y Y)
      le := fun _ _ _ => R.base.alg_of_const
      rk_eq {_ _ Y} _ := tendsto_nhds_unique (Maass.tendsto_rk_ultralimit 𝒰 _) (tendsto_const_nhds.congr' ((dom Y).mono fun _ h => by simp [y, h]))
      le_comap {_ _ _ _ f Y Z} _ _ l := by
        rw [← Maass.ultralimit_comap]
        refine Maass.ultralimit_mono₄ ?_
        filter_upwards [dom Y, dom Z] with i h k
        simpa [y, h, k] using (val v).le_comap (((c i).emb.mono h (Class.comap _ k) l).trans_eq ((c i).emb.map_comap f k))
      map_perm g _ _ := by simp only [move]; exact Maass.ultralimit_perm _ g
      map_map f Y m := by
        rw [← Maass.ultralimit_map₂]
        refine Maass.ultralimit_congr₄ ((dom Y).mono fun i h => ?_)
        simp [y, h, Class.map, val_map v f ((c i).neutral h (R.base.C.neutral m))] }
  have value {ι : Type} [Finite ι] (X : L.Sub ι) : p (R.ext X) = Maass.udiag 𝒰 _ (val v X) := Maass.ultralimit_congr₄ ((fix (R.ext X) X).mono fun _ h => by simp [y, h])
  let P : Class L := Θ.field.toClass ⊓ R.base.Expr.preimage R.ext.toHom
  have dense : Θ.field.toClass ≤ P.closure := SubField.adjoin_le_class P.closed_closure (fun _ _ _ n => P.le_closure ⟨Θ.constants_le n, Class.le_adjoin _ _ (R.const n)⟩)
    fun g t => P.le_closure ⟨Θ.field.perm_mem g (Θ.mem t), by simpa [Ext.map_perm] using R.base.expr_copy g (Flow.line.real t)⟩
  have alg {ι : Type} [Finite ι] {X : L.Sub ι} (m : Θ.field X) : R.base.Alg (R.ext X) :=
    closure_minimal (s := {X | P X}) (fun _ h => R.base.alg_of_expr h.2) (R.base.closed_alg.preimage R.ext.toEmb ι) (dense m)
  have tr (u) : Θ.field ≤ ((SitedFieldEmbedding.toPartialFieldEmb ⟨R.ext.toEmb, R.ext.map_perm⟩ ⊤).comp (flow (Flow.line.pos u)) fun _ _ _ _ => trivial).equalizer
      (PartialFieldEmb.comp (F := Θ.field) (⟨R.base.tr u, fun g _ _ => R.base.tr_perm u g _⟩ : PartialFieldEmb ⟨R.base.Alg, R.base.closed_alg, fun _ _ => R.base.alg_perm.2⟩ L') (SitedFieldEmbedding.toPartialFieldEmb ⟨R.ext.toEmb, R.ext.map_perm⟩ _)
        fun _ _ _ m => alg m) :=
    fieldOf_le.2 ⟨fun _ _ _ n => PartialFieldEmb.equalizer_apply.2 ⟨⟨constants_le n, Θ.constants_le n⟩, (congrArg (R.ext ·) (flow_neutral _ n)).trans (R.base.tr_const (R.const n)).symm⟩,
      fun t => PartialFieldEmb.equalizer_apply.2 ⟨⟨galExt.le (Θ.mem t), Θ.mem t⟩, (congrArg (R.ext ·) (flow_theta _ t)).trans (by simpa using! (R.base.tr_code u (Flow.line.real t)).symm)⟩⟩
  replace tr u {ι : Type} [Finite ι] {X : L.Sub ι} (m : Θ.field X) : R.base.tr u (R.ext X) = R.ext (flow (Flow.line.pos u) X) := (PartialFieldEmb.equalizer_apply.1 (tr u m)).2.symm
  have key {Y : L.Sub ι} (m : P Y) {ε} (pos : 0 < ε) : ∀ᶠ t in atBot, rk (Y.map f) - 2 * ε < rk ((val v (flow t Y)).map f) := by
    obtain ⟨N, n, i⟩ := (rich (F := constants L) le_rfl).exists_isCompl (Maass.exchangeable_of_constants_le le_rfl (Y.map f))
    obtain ⟨S, c, o⟩ := exists_on (Y.prod N); obtain ⟨g, d⟩ := Site.exists_disjoint c R.base.σ.countable
    have m' : P (Y.prod N) := P.prod m ⟨Θ.constants_le n, Class.le_adjoin _ _ (R.const n)⟩
    have sum {Λ : Lin} (A : Λ.Sub ι) (B) : (A.prod B).map (f.comp .fst + .snd) = A.map f ⊔ B := by
      ext; rw [Lin.Sub.mem_sup]
      exact ⟨fun ⟨y, m, e⟩ => ⟨_, ⟨_, (mem_prod.1 m).1, rfl⟩, _, (mem_prod.1 m).2, by simpa using e⟩, fun ⟨_, ⟨a, m, k⟩, b, n, e⟩ => ⟨Sum.elim a b, mem_prod.2 ⟨m, n⟩, by simpa [k]⟩⟩
    filter_upwards [tendsto_full p (fun u h => AddSubgroup.mem_bot.1 (free.le fun _ _ X m => (Maass.udiag 𝒰 _).eq_iff.1 (by
      rw [← value, ← value, ← tr u m]
      exact h _ (alg m)))) (f.comp .fst + .snd)
      (X := perm g (R.ext (Y.prod N))) (Constants.expr_perm (C := R.base.C) (A := R.base.A) g m'.2) (On.compl (On.image (SitedFieldEmbedding.on ⟨R.ext.toEmb, R.ext.map_perm⟩ o) g) d) (by rw [← Hom.map_map, ← Hom.map_map, sum, i.sup_eq_top]; simp) pos] with t h
    rw [← R.ext.map_perm, tr _ (Θ.field.perm_mem g m'.1), value, Flow.pos_real, (flow t).map_perm g (galExt.le m'.1), val_perm, excess_of_ge₂ le_top, ← Hom.map_map, ← Hom.map_map,
      Emb.rk_eq, Emb.rk_eq, PHom.map_prod _ (galExt.le m.1) (constants_le n), Lax.map_prod, sum, rk_top] at h
    have := rk_sup_le ((val v (flow t Y)).map f) (val v (flow t N))
    rw [Spec.rk_eq, (flow t).rk_eq (constants_le n)] at this
    linarith [Maass.rk_add_of_isCompl i]
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  obtain ⟨Y, m, d⟩ := Metric.mem_closure_iff.1 (dense x) (ε / 4) (by positivity)
  filter_upwards [key m (div_pos pos four_pos)] with t h
  have a := abs_le.1 ((abs_rk_sub_le ..).trans (dist_map_le f X Y))
  have b := abs_le.1 ((abs_rk_sub_le ..).trans ((dist_map_le f ..).trans (((val v).dist_le ..).trans ((flow t).dist_eq (galExt.le x) (galExt.le m.1)).le)))
  have c := rk_mono ((val v).map_le (flow t X) f)
  rw [Spec.rk_eq, ← PHom.map_map _ _ (galExt.le x), (flow t).rk_eq (Class.map _ (galExt.le x))] at c
  exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem exists_generic (free : periods v = ⊥) {𝒰 : Ultrafilter ℝ} (le : (𝒰 : Filter ℝ) ≤ atBot) :
    ∃ σ : PartialFieldEmb Kbar (FieldUltrapower 𝒰 (Fib v)), ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Kbar X → σ X = ulim 𝒰 fun t => val v (flow t X) := by
  let y := Point.ulim 𝒰 fun t => (point v).after (flow t).toSitedFieldEmbedding
  let y' := (y.toPPoint ⊤).comp (Kbar.toLin).toPPoint fun _ _ _ _ => trivial
  have value {ι : Type} [Finite ι] {X : L.Sub ι} (m : Kbar X) : y' X = ulim 𝒰 fun t => val v (flow t X) :=
    congrArg (fun X => ulim 𝒰 fun t => val v (flow t X)) (Kbar.incl_toLin m)
  let σ := (y'.restrict galExt.le).toPartialFieldEmb fun _ _ X Y a b => by
    have m := Θ.field.prod a b
    have := hasLim_flow (v := v) (galExt.le m)
    have := tendsto_nhds_unique ((tendsto_generic free (.fst + .snd) m).mono_left le) (Maass.tendsto_rk_ultralimit 𝒰 _)
    rw [Maass.ultralimit_map₂, ← value (galExt.le m), y'.map_prod (galExt.le a) (galExt.le b), ← Lin.Sub.sup_eq_map, ← Lin.Sub.sup_eq_map] at this
    exact this.le
  obtain ⟨_, _, _, ⟨i⟩⟩ := Moduli.Tripod.exists_complete (FieldUltrapower 𝒰 (Fib v))
  obtain ⟨Ω, _, _, j, τ, e⟩ := ((Theory.out L).facts galExt (rich Θ.constants_le)).extend ((i.toPartialFieldEmb ⊤).comp σ fun _ _ _ _ => trivial)
  obtain ⟨g, k⟩ := galExt.action.conjugate τ.toSitedFieldEmbedding.toPoint ((j.comp i).toPoint.comp y)
    fun _ _ X m => ((e (galExt.fixed_action.le m)).trans (congrArg (j <| i <| y ·) (Kbar.toLin_incl X))).symm
  refine ⟨y'.toPartialFieldEmb fun _ _ X Y a b => ?_, value⟩
  have : dist (y' X) (y' Y) = dist X Y :=
    ((j.comp i).dist_eq ..).symm.trans ((congrArg₂ dist (k (Kbar.toLin X)) (k (Kbar.toLin Y))).trans (by simp [-PartialFieldEmb.toFEmb_apply, a, b]))
  simp only [rk_sup_eq_dist, this, y'.rk_eq a, y'.rk_eq b, le_rfl]

end Arakelov.Places
