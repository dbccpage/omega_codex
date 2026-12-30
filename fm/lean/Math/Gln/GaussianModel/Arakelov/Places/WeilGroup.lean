import Gln.GaussianModel.Arakelov.Places.Main
import Gln.GaussianModel.Arakelov.Places.EllipticCurveRepresentation
import Gln.GaussianModel.Arakelov.Statement.Hodge

noncomputable section
namespace Arakelov.Places
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Laurent Filter Topology MeasureTheory GaussianVarieties GaussianVarieties.Statement Setting Ground Function Arakelov.Statement
open QuaternionForms (CField Translations OpsIn Special WeilReal)
open Maass.Reduction.ValuationRanks.Valuations (exists_value exists_proj)
variable [Ground] {v v' : L.Place} {K : Type} [CField K]

theorem isInfinite_iff : IsInfinite v ↔ periods v = ⊤ :=
  ⟨fun h => top_unique fun t _ => let ⟨_, e, fix⟩ := h _ (Real.exp_pos t); Real.exp_injective e ▸ fix.period,
    fun h t pos => by simpa only [Real.exp_log pos] using exists_fixes (t := Real.log t) (h.ge trivial)⟩

theorem frequently_infty : ∃ᵐ v : L.Place, 0 < order matrices.infty v := fun h => (integral_nonpos_of_ae (Eventually.mono h fun _ => not_lt.1)).not_gt
  (by rw [integral_order (V := matrices.infty) (spot_nonneg none)]; simp)

theorem exists_conjugate (h : IsInfinite v) (h' : IsInfinite v') : ∃ z : Z, ∀ g, Fixes (z * g * z⁻¹) v' ↔ Fixes g v := by
  rw [isInfinite_iff] at h h'
  obtain ⟨z, agree⟩ := exists_agree (h.trans_ne top_ne_bot) (h'.trans h.symm)
  have key g {ι : Type} [Finite ι] {X : L.Sub ι} (m : Kbar X) : val v' (act (z * g * z⁻¹) (act z X)) = val v' (act z X) ↔ val v (act g X) = val v X := by
    rw [← act_mul _ _ m, inv_mul_cancel_right, act_mul _ _ m, ← dist_eq_zero, dist_eq_excess_add_excess, agree.same (act_mem g m) m, agree.same m (act_mem g m), ← dist_eq_excess_add_excess, dist_eq_zero]
  exact ⟨z, fun g => ⟨fun h _ _ _ m => (key g m).1 (h (act_mem z m)), fun h _ _ _ m => by
    simpa only [← act_mul z z⁻¹ m, mul_inv_cancel, act_one m] using (key g (act_mem z⁻¹ m)).2 (h (act_mem _ m))⟩⟩

structure PresentsClosure (ψ : OpsIn K L) (β : Translations K (Flow.line × G)) : Prop extends ψ.Presents Kbar where
  act (σ a) : (ψ (β σ a)).graph = act (anti σ) (ψ a).graph

theorem exists_presentsClosure : ∃ (K : Type) (_ : CField K) (β : _) (ψ : OpsIn K L), PresentsClosure ψ β := by
  have := (QuaternionForms.Global.hasProducts_large constants_le).lin
  let K := QuaternionForms.Global.ops Kbar constants_le
  have m a : Kbar (K.incl a).graph := K.incl_mem a
  obtain ⟨i, e⟩ := OpHom.exists_comp_eq K.incl (.ofFEmb Kbar.incl) fun a => (range_graph_iff _).1 ((Kbar.exists_incl (m a)).imp fun _ => .intro trivial)
  have ex σ : ∃ f : OpHom K.Field K.Field, ∀ a, (K.incl (f a)).graph = act (anti σ) (K.incl a).graph :=
    (OpHom.exists_comp_eq ((OpHom.ofFEmb (act (anti σ)).toSitedFieldEmbedding).comp i) K.incl fun a => K.exists_incl (by simp [K, act_mem])).imp fun f h a => by
      rw [← OpHom.comp_apply, h, ← e]; simp
  choose f h using ex
  have ext {a b} (e : (K.incl a).graph = (K.incl b).graph) : a = b := K.incl.injective (Op.graph_inj.1 e)
  have p : (OpsIn.of K.incl).Presents Kbar := ⟨Set.ext_iff.1 K.range_incl _, K.incl_mem_consts.symm⟩
  refine ⟨K.Field, _, (⟨f, fun a => ext (by rw [h, anti_one, act_one (m a)]), fun σ τ a => ext (by rw [h, h, h, anti_mul, act_mul _ _ (m a)]),
    fun σ _ c => ext (by rw [h]; exact act_neutral _ (p.mem_consts.1 c)), fun a => ?_, fun σ k => ?_⟩ : Translations K.Field Z), .of K.incl, p, h⟩
  · rw [(Op.isUniformEmbedding_graph.isEmbedding.comp K.incl.isometry.isEmbedding).continuous_iff]
    simpa [comp_def, h] using (continuous_act (m a)).comp continuous_anti
  have eq : (act (anti σ)).toSitedFieldEmbedding = Kbar.incl := fEmb_ext fun x => by
    obtain ⟨a, e⟩ := K.exists_incl (a := OpHom.ofFEmb Kbar.incl x) (by simp [K])
    simpa [k, e] using (h σ a).symm
  have fix (ι : Type) [Finite ι] (X : L.Sub ι) (m : Kbar X) : flow σ.1.toAdd (galExt σ.2 X) = X := by
    obtain ⟨X, rfl⟩ := Kbar.exists_incl m
    simpa [act_apply, anti] using congrArg (fun f : SitedFieldEmbedding _ _ => f X) eq
  have e := fix _ _ (galExt.le (Θ.mem 0))
  rw [(galExt.fixed_iff.1 (Θ.mem 0)).2, flow_theta, zero_add] at e
  replace e := Θ.cover.injective_theta e
  exact Prod.ext e (galExt.faithful _ fun ι _ X m => by simpa only [e, (flow_spec (galExt.mem _ m)).1] using fix ι X m)

namespace PresentsClosure
variable {ψ : OpsIn K L} {β : Translations K (Flow.line × G)} (k : PresentsClosure ψ β)
include k

theorem exists_hom {K' : Type} [CField K'] {φ : OpsIn K' L} {N} (h : φ.Presents N) (le : N ≤ Kbar) : ∃ i : OpHom K' K, ∀ a, ψ (i a) = φ a :=
  QuaternionForms.OpHom.exists_factor (C := Op L) ⟨φ.1, φ.2, φ.3⟩ ⟨ψ.1, ψ.2, ψ.3⟩ fun a => k.mem_range.2 (le (h.mem_range.1 ⟨a, rfl⟩))

theorem exists_special (v) : ∃ (E : Type) (_ : CField E) (z : Special K E), ∀ σ, σ ∈ β.periods z ↔ Fixes (anti σ) v := by
  obtain ⟨E, _, z, χ, p, -⟩ := Special.exists_of_point ψ (point v) fun c m => QuaternionForms.HasValue.exists_iff.2 <| by
    change (val v _).comap _ = _
    rw [← val_comap v _ (k.mem_consts.1 m)]; simp
  refine ⟨E, _, z, fun σ => ?_⟩
  let z' := z.comp (β σ) fun c m => z.finite.const_mem ((β.const σ m).symm ▸ m)
  refine ⟨fun m ι _ X x => ?_, fun m a => ?_⟩; swap
  · have : z'.IsPoint ψ (point v) χ := .of_entire fun a e => by
      rw [Special.comp_apply]
      exact .trans (by rw [k.act]; exact (m (k.mem_range.1 ⟨a, rfl⟩)).symm) (p.hasValue (a := β σ a) ((Special.mem_comp _).1 (z'.entire_le e)))
    simpa [z'] using congrArg (· a) (this.unique p)
  have := Fintype.ofFinite ι
  obtain ⟨e, mem, proj⟩ := exists_proj v (.of_le constants_le) x
  obtain ⟨e', value⟩ := exists_value proj.pol
  have has j : Kbar.HasMap (entry e j) := .comp (.ofMat _) (mem.comp (.ofMat _))
  have moved := hasValue_join (x := val v) (c := fun j => (Setting.act (anti σ)).onMap (entry e j)) (c' := entry e') fun j => by
    have h : val v (entry e j).graph = (entry e' j).graph := (value.comp (.ofMat _)).mat_comp _
    obtain ⟨a, q⟩ := (k.mem_range (x := GaussianCohomology.Mirror.of.symm (toMap.symm (entry e j)))).2 (by simpa [← graph_toMap] using! has j)
    replace q : (ψ a).graph = (entry e j).graph := by simp [q, ← graph_toMap]
    have fin : a ∈ z.finite := z.pol_eq_zero.1 ((p.pol_eq a).trans (by simp [q, h]))
    refine Eq.trans ?_ h
    rw [PHom.graph_onMap _ (has j), ← q, ← k.act]
    exact Eq.trans (p.hasValue ((Special.mem_comp _).1 ((show z' = z from Special.ext (by simpa [z'] using! m)).symm ▸ fin : a ∈ z'.finite))) (m a ▸ (p.hasValue fin).symm)
  rw [← (onMap_join _ has).2, join_entry, join_entry] at moved
  refine (eq_of_le_of_rk_le ((proj.value value).ge.trans (Lin.Map.image_le_iff.2 fun _ _ => Lin.Map.mem_preimage.2 (moved.mem (X := ⊤) (by simp) ?_))) (by simp [x])).symm
  simp [← proj.range, mem]

end PresentsClosure

theorem exists_extension {α : Translations K Flow.line} {φ : OpsIn K L} (h : φ.PresentsCover Θ.cover α) {Z' : Flow} (N : Cover Θ Z') :
    ∃ (X : α.Extension Z') (ψ : OpsIn X.L L), ψ.PresentsCover N X.β ∧ ∀ a, ψ (X.i a) = φ a := by
  obtain ⟨K', _, β, ψ, k⟩ := QuaternionForms.exists_presentsCover N
  obtain ⟨i, e⟩ : ∃ i : OpHom K K', ∀ a, ψ (i a) = φ a := QuaternionForms.OpHom.exists_factor (C := Op L) ⟨φ.1, φ.2, φ.3⟩ ⟨ψ.1, ψ.2, ψ.3⟩
    fun a => k.mem_range.2 (N.le (h.mem_range.1 ⟨a, rfl⟩))
  have inj : Injective ψ := OpHom.injective (⟨ψ.1, ψ.2, ψ.3⟩ : OpHom K' (Op L))
  have back {a} (m : Θ.field (ψ a).graph) : a ∈ Set.range i := (h.mem_range.2 m).imp fun b f => inj ((e b).trans f)
  have const (a) : i a ∈ QuaternionForms.consts K' ↔ a ∈ QuaternionForms.consts K := by rw [k.mem_consts, e, h.mem_consts]
  refine ⟨⟨K', β, i, Z'.toLine.surjective, Z'.isCompact_ker, ⟨fun m => ?_, fun ⟨a, m, e⟩ => e ▸ (const a).2 m⟩, fun σ a => inj (Op.graph_inj.1 ?_),
    fun {a} f => back (N.fixed (k.mem_range.1 ⟨a, rfl⟩) fun g z => by rw [← k.act, f g z])⟩, ψ, k, e⟩
  · obtain ⟨a, rfl⟩ := back (Θ.constants_le (k.mem_consts.1 m)); exact ⟨a, (const a).1 m, rfl⟩
  rw [k.act, e, e, h.act]; exact N.apply_eq Θ.cover.toAbove rfl (h.mem_range.1 ⟨a, rfl⟩)

theorem exists_isWeil (ι : WeilReal →ₜ* Z) (inj : Injective ι) (mod : ∀ w, modulus (ι w) = ‖w.1.1‖ ^ 2) (range : ∀ g, Fixes (anti g) v ↔ ∃ w, ι w = g) : ∃ h j, IsWeil v h j := by
  let c : ℂˣ →ₜ* WeilReal := ⟨(Units.map Quaternion.ofComplex.toMonoidHom).codRestrict _ fun _ => .inl ⟨rfl, rfl⟩,
    (Continuous.units_map _ Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional).subtype_mk _⟩
  obtain ⟨j, hj⟩ : ∃ j : WeilReal, j.1.1.re = 0 ∧ j.1.1.imI = 0 ∧ j.1.1.imJ = 1 ∧ j.1.1.imK = 0 :=
    ⟨⟨.mk0 ⟨0, 0, 1, 0⟩ fun e => one_ne_zero (congrArg (·.imJ) e), .inr ⟨rfl, rfl⟩⟩, rfl, rfl, rfl, rfl⟩
  have hc z : (c z).1.1 = (z.1 : Quaternion ℝ) := rfl
  clear_value c
  have ext {a b : WeilReal} (e : a.1.1 = b.1.1) : a = b := Subtype.ext (Units.ext e)
  have mul a b : anti (ι a) * anti (ι b) = anti (ι (b * a)) := by simp
  refine ⟨⟨.mk' (fun z => anti (ι (c z))) fun a b => by rw [mul, mul_comm a, _root_.map_mul c], continuous_anti.comp (ι.comp c).2⟩, anti (ι j),
    fun a b e => ?_, fun z => (mod _).trans ?_, (mul ..).trans (congrArg (anti <| ι ·) (ext ?_)),
    fun z => (mul ..).trans (.trans (congrArg (anti <| ι ·) (ext ?_)) (mul ..).symm), fun g => ?_⟩
  · exact Units.ext (Quaternion.ofComplex.injective ((hc a).symm.trans ((congrArg (·.1.1) (inj (Involutive.injective anti_anti e))).trans (hc b))))
  · rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Complex.sq_norm]; simp [hc, Quaternion.normSq_def', Complex.normSq_apply, sq]
  · ext <;> simp [hj, hc]
  · ext <;> simp [hj, hc]
  obtain ⟨g, rfl⟩ := Involutive.surjective anti_anti g
  change _ ↔ ∃ z, _ = anti (ι (c z)) ∨ _ = _ * anti (ι (c z))
  simp only [range, mul, (Involutive.injective anti_anti).eq_iff]
  refine ⟨?_, fun ⟨_, h⟩ => h.elim (⟨_, ·.symm⟩) (⟨_, ·.symm⟩)⟩
  have key (w : WeilReal) (h : w.1.1.imJ = 0 ∧ w.1.1.imK = 0) : ∃ z, w = c z :=
    have e : w.1.1 = (⟨w.1.1.re, w.1.1.imI⟩ : ℂ) := by ext <;> simp [h]
    ⟨.mk0 _ fun z => w.1.ne_zero (e.trans (congrArg _ z)), ext (e.trans (by rw [hc]; rfl))⟩
  rintro ⟨w, rfl⟩
  obtain h | h := w.2
  · exact (key w h).imp fun _ e => .inl (congrArg _ e)
  exact (key (w * j⁻¹) (by simp [Quaternion.inv_def, h, hj])).imp fun _ e => .inr (congrArg _ (mul_inv_eq_iff_eq_mul.1 e))

variable {γ : Germs F R} {σ : Z → Qbar ≃+* Qbar} {T : EquivariantWeilCohomology γ modulus σ fun z => actOp z} (two : GaussianVarieties.Statement.FrobeniusCountsPoints T)
include two

open scoped Matrix.Norms.Operator in
theorem exists_form {α : Translations K Flow.line} {φ : OpsIn K L} (h : φ.PresentsCover Θ.cover α) :
    ∃ (Z' : Flow) (N : Cover Θ Z') (q : _) (X : α.Extension Z') (ψ : OpsIn X.L L) (κ : _), IsLevel N q ∧ (ψ.PresentsCover N X.β ∧ ∀ a, ψ (X.i a) = φ a) ∧
      QuaternionForms.Cone.Arithmetic X.β κ ∧
      QuaternionForms.Cone.HasForm κ (QuaternionForms.frobTrace QuaternionForms.Cone.Forms.cubic ·) ∧ ∀ z, T.act (X := cubic) (anti z) = 1 → q z = 1 := by
  obtain ⟨π, flat, det, ker, trace⟩ := exists_spin T two
  obtain ⟨Z', N, q, ρ, lie, l, e, faithful⟩ := exists_lie (.comp ⟨Submonoid.subtype _, continuous_subtype_val⟩ π)
  replace e z : ρ (q z) = (π z).1 := e z
  obtain ⟨X, ψ, k, base⟩ := exists_extension h N
  obtain ⟨_, _, _, κ, A, -⟩ := k.arithmetic
  refine ⟨Z', N, q, X, ψ, κ, l, ⟨k, base⟩, A, ?_, fun z h => faithful z (ker z h).1 (congrArg Subtype.val (ker z h).2)⟩
  let f : Z' →ₜ* Matrix.unitaryGroup (Fin 2) ℂ := ⟨ρ.1.codRestrict _ (l.surjective.forall.2 fun z => (e z).symm.subst (π z).2), ρ.2.subtype_mk _⟩
  have frob : X.Frobenius f fun p g => ∀ z ∈ g.1.charpoly.roots, z + z⁻¹ = QuaternionForms.frobTrace QuaternionForms.Cone.Forms.cubic p / √p := by
    obtain ⟨B, m, -, inj⟩ := N.exists_primitive; obtain ⟨V, near, lie⟩ := lie
    have small := N.asymptotic m inj le_rfl (θ := 1) (by simp [N.act.one_apply m, tendsto_const_nhds]) near
    simp only [Pi.one_apply, Flow.pos_one, inv_one, one_mul] at small
    refine (eventually_prime (exists_of_likely ((likely_over (ae_periods.mono fun _ h p => h.1 p)).and (small.and (trace.and exists_frobenius))))).mono fun p h prime => ?_
    obtain ⟨v, per, small, trace, z, mod, fix⟩ := h prime
    obtain ⟨z, rfl⟩ := Involutive.surjective anti_anti z
    obtain ⟨o, -, D, spots⟩ := exists_below k (per.trans_ne (periods_ne _))
    refine ⟨o, (spots _).2 per, fun u m z => ?_, q z, D.ge fun _ _ X m => by rw [l.act z m, fix (l.le m)], (l.pos z).trans ((Real.log_exp _).symm.trans (congrArg _ mod)), fun x m => ?_⟩
    · rw [Subgroup.mem_bot.1 ((lie (o.D ⊓ Z'.ker) fun u m => small u (D.le m.1) m.2).le ⟨m, z⟩), _root_.map_one]
    replace m : (ρ (q z)).charpoly.IsRoot x := Polynomial.isRoot_of_mem_roots m
    simp [e, Matrix.charpoly_fin_two, det] at m
    rw [← trace z mod fix]; generalize (π z).1.trace = t at m; clear * - m; grind
  obtain ⟨M, k⟩ := eventually_atTop.1 (Translations.Extension.Frobenius.ae (f := f.1) frob A)
  choose! θ poly k using k
  let r : Zeros.URep Z' := ⟨Fin 2, ρ.1, ρ.2, fun z => congrArg Subtype.val (_root_.map_inv f z), fun t => (l.real t ▸ e _ :).trans (congrArg _ (flat _))⟩
  refine ⟨r, θ, two_pos, eventually_atTop.2 ⟨M, fun p l hp j z => k p l hp j z _ (r.continuous_char.measurable (.singleton _)) fun g z q => ?_⟩, eventually_atTop.2 ⟨M, poly⟩⟩
  change r.char _ = _
  rw [r.char_comm, inv_mul_cancel_left]; exact congr(Matrix.trace $(q.trans (map_pow ..).symm).1)

theorem weil (h : IsInfinite v) : (∃ h j, IsWeil v h j) ∧ ∀ z, Fixes z v → T.act (X := cubic) z = 1 → z = 1 := by
  obtain ⟨K, _, α, φ, p⟩ := QuaternionForms.exists_presentsCover Θ.cover
  obtain ⟨K', _, β, ψ, k⟩ := exists_presentsClosure
  have := p.integral
  obtain ⟨i, e⟩ := k.exists_hom p.toPresents galExt.le
  have ext {a b} (e : (ψ a).graph = (ψ b).graph) : a = b := OpHom.injective (⟨ψ.1, ψ.2, ψ.3⟩ : OpHom K' (Op L)) (Op.graph_inj.1 e)
  have back {a} (m : Θ.field (ψ a).graph) : a ∈ Set.range i := (p.mem_range.2 m).imp fun b f => ext (by rw [e, f])
  have const a : i a ∈ QuaternionForms.consts K' ↔ a ∈ QuaternionForms.consts K := by rw [k.mem_consts, e, p.mem_consts]
  have x : β.Extends α i (.fst _ G) := by
    refine ⟨Prod.fst_surjective, isProperMap_fst_of_compactSpace.isCompact_preimage isCompact_singleton, ⟨fun m => ?_, fun ⟨a, m, e⟩ => e ▸ (const a).2 m⟩, fun σ a => ext ?_,
      fun {a} f => back (galExt.fixed_iff.2 ⟨k.mem_range.1 ⟨a, rfl⟩, fun g => ?_⟩)⟩
    · obtain ⟨a, rfl⟩ := back (Θ.constants_le (k.mem_consts.1 m)); exact ⟨a, (const a).1 m, rfl⟩
    · have m := p.mem_range.1 ⟨a, rfl⟩
      rw [k.act, e, e, p.act, cover_act _ m, act_apply, (galExt.fixed_iff.1 m).2]; rfl
    conv_rhs => rw [← f (1, g) rfl, k.act, act_apply]
    exact .symm (((flow_spec (galExt.mem _ (k.mem_range.1 ⟨a, rfl⟩))).1).trans (congrArg (galExt · _) (inv_inv g)))
  obtain ⟨Z', N, q, X, χ, κ, l, r, A, form, ker⟩ := exists_form two p
  obtain ⟨j, e'⟩ := k.exists_hom r.1.toPresents l.le
  let level : Translations.Level α β i (Z := Z') q := ⟨X, j, fun a => ext (by rw [e', r.2, e]), fun σ a => ext (by rw [k.act, e', e', r.1.act]; exact (l.act _ (r.1.mem_range.1 ⟨a, rfl⟩)).symm)⟩
  obtain ⟨E, _, z, stab⟩ := k.exists_special v
  have all (t : Flow.line) : t ∈ α.periods (x.restrict z) := fun a => by
    obtain ⟨w, mod, fix⟩ := h _ (Real.exp_pos (Flow.line.pos t))
    obtain rfl : w.1 = t := Real.exp_injective mod
    have := (stab (anti w)).2 (by simpa) (i a)
    erw [x.apply_map] at this; simpa using! this
  obtain ⟨_, B⟩ := α.arithmetic
  have := B.closed
  obtain ⟨o, eq⟩ := B.curve.some.exists_place (z := x.restrict z) fun e => by simpa using congrArg Flow.line.pos (Subgroup.mem_bot.1 (e.le (all (Flow.line.real 1))))
  have fin := (congrArg Special.finite eq.symm).trans (Special.finite_map ..)
  have spot : o.IsOver none := Set.eq_univ_of_forall fun t => ⟨⟨Flow.line.real t, (Translations.periods_congr fin).le (all _)⟩, Flow.line.pos_real t⟩
  obtain ⟨C⟩ := B.nonempty_completion o
  obtain ⟨M, w, -, u⟩ := Translations.exists_largest_infinity C ⟨_, X, κ, _, _, A, form, QuaternionForms.Cone.Forms.weightTwo_cubic, nofun⟩ spot
  obtain ⟨f⟩ := x.nonempty_embedding M
  have inj {s} (h : q (f.ι s) = 1) : s = 1 := by
    obtain ⟨g, -, e⟩ := f.level level (M.localisation X)
    have one := conj_eq_one_iff.1 ((e s).symm.trans h)
    exact M.obeys.eq_one (M.line spot) (M.ne_top spot) (by rw [← (M.localisation X).r.pos_map, show (M.localisation X).r s = 1 from Subtype.ext one, QuaternionForms.pos_one])
      (QuaternionForms.Shape.rot_eq_one ((M.localisation X).image_ker spot M.obeys A form QuaternionForms.Cone.Forms.weightTwo_cubic nofun) (Subtype.ext one) ▸ one_mem _)
  obtain ⟨g, c⟩ := x.exists_conj (t := 1) (f.restrict_place x) (by rwa [one_smul])
  let ι : WeilReal →ₜ* Flow.line × G := .comp ⟨(MulAut.conj g).toMonoidHom.comp f.ι, ((f.continuous x).const_mul g).mul_const g⁻¹⟩ (w.symm : WeilReal →ₜ* _)
  have range s : Fixes (anti s) v ↔ ∃ w, ι w = s :=
    (stab s).symm.trans (Set.ext_iff.1 ((congrArg SetLike.coe c).trans ((f.periods_shift x g).trans (w.symm.surjective.range_comp _).symm)) s)
  replace inj {s} (h : q (ι s) = 1) : s = 1 := w.symm.toMulEquiv.map_eq_one_iff.1 (inj (isConj_one_left.1 (h ▸ q.1.map_isConj (isConj_iff.2 ⟨g, rfl⟩))))
  refine ⟨exists_isWeil ι ((injective_iff_map_eq_one ι).2 fun s e => inj ((congrArg q e).trans (_root_.map_one q))) (w.surjective.forall.2 fun s => ?_) range, fun z fix one => ?_⟩
  · rw [u, QuaternionForms.Shape.norm_u_sq]
    exact congrArg Real.exp (.trans (congrArg Flow.line.pos (show (ι (w s)).1 = M.M.π s from
      (mul_inv_cancel_comm (G := Multiplicative ℝ) g.1 (f.ι (w.symm (w s))).1).trans (by rw [w.symm_apply_apply, f.fst]))) (M.M.π.pos_map s))
  obtain ⟨z, rfl⟩ := Involutive.surjective anti_anti z
  obtain ⟨s, rfl⟩ := (range z).1 fix
  rw [inj (ker _ one)]; exact (congrArg anti (_root_.map_one ι)).trans anti_one

theorem local_group : (∃ v, IsInfinite v) ∧ ∀ v, IsInfinite v → ∃ h j, IsWeil v h j :=
  ⟨(frequently_infty.mp ae_infinite).exists, fun _ h => (weil two h).1⟩

theorem faithful {h j} (w : IsWeil v h j) : ∃ X, Injective fun z => T.act (X := X) (h z) := by
  have fix z := (w.fixes _).2 ⟨z, .inl rfl⟩
  have inf : IsInfinite v := fun t pos => ⟨_, (w.modulus_eq (.mk0 (√t) (by simpa using Real.sqrt_ne_zero'.2 pos))).trans (by simp [pos.le]), fix _⟩
  exact ⟨cubic, (injective_iff_map_eq_one (T.act.comp h.1)).2 fun z e => w.injective (((weil two inf).2 _ (fix z) e).trans (_root_.map_one h).symm)⟩

end Arakelov.Places
