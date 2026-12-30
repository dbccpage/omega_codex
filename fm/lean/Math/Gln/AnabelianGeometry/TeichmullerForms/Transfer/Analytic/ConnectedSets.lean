import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Analytic.NearbyPoints
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Charts

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set

section topology
variable {Y Z : Type*} [TopologicalSpace Y] [T2Space Y] [MetricSpace Z] {B U : Set Y} {a : Y}

theorem exists_compact_partition (hB : IsCompact B) (ha : a ∈ B) (hU : IsOpen U) (h : connectedComponentIn B a ⊆ U) :
    ∃ N N', IsCompact N ∧ IsCompact N' ∧ Disjoint N N' ∧ N ∪ N' = B ∧ a ∈ N ∧ N ⊆ U := by
  have := isCompact_iff_compactSpace.1 hB
  rw [connectedComponentIn_eq_image ha, image_subset_iff, connectedComponent_eq_iInter_isClopen] at h
  have : Nonempty {s : Set B // IsClopen s ∧ ⟨a, ha⟩ ∈ s} := ⟨⟨univ, isClopen_univ, trivial⟩⟩
  obtain ⟨⟨N, hN, haN⟩, h⟩ := exists_subset_nhds_of_compactSpace
    (V := fun s : {s : Set B // IsClopen s ∧ ⟨a, ha⟩ ∈ s} => s.1)
    (fun s t => ⟨⟨_, s.2.1.inter t.2.1, s.2.2, t.2.2⟩, inter_subset_left, inter_subset_right⟩) (fun s => s.2.1.1)
    ((hU.preimage continuous_subtype_val).mem_nhdsSet.2 h)
  exact ⟨_, _, hN.1.isCompact.image continuous_subtype_val, hN.compl.1.isCompact.image continuous_subtype_val,
    disjoint_image_of_injective Subtype.val_injective disjoint_compl_right,
    by rw [← image_union, union_compl_self, Subtype.coe_image_univ], ⟨_, haN, rfl⟩, image_subset_iff.2 h⟩

theorem eventually_of_small_image (hB : IsCompact B) {π : Y → Z} (hπ : Continuous π)
    (hd : ∀ y ∈ B, IsTotallyDisconnected (B ∩ π ⁻¹' {π y})) {P : Set Y → Prop}
    (hP : ∀ y ∈ B, ∃ U ∈ 𝓝 y, ∀ V ⊆ B, V ⊆ U → IsPreconnected V → P V) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ y ∈ B, ∀ V ⊆ B, IsPreconnected V → y ∈ V → (∀ v ∈ V, dist (π v) (π y) ≤ r) → P V := by
  refine hB.eventually_forall_of_forall_eventually fun y hy => ?_
  obtain ⟨U, hU, hP⟩ := hP y hy
  have hy' : y ∈ B ∩ π ⁻¹' {π y} := ⟨hy, rfl⟩
  obtain ⟨N, N', hN, hN', hdis, hun, hyN, hNU⟩ := exists_compact_partition (U := interior U)
    (hB.inter_right (isClosed_singleton.preimage hπ)) hy' isOpen_interior fun x hx =>
      hd y hy _ (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn (mem_connectedComponentIn hy') hx ▸
        mem_interior_iff_mem_nhds.2 hU
  obtain ⟨O, O', hO, hO', h1, h2, hOO⟩ := SeparatedNhds.of_isCompact_isCompact hN hN' hdis
  replace hO := hO.inter (isOpen_interior (s := U))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ((hB.diff (hO.union hO')).image hπ).isClosed.isOpen_compl (π y)
    fun ⟨x, hx, e⟩ => hx.2 (union_subset_union (subset_inter h1 hNU) h2 (hun.ge ⟨hx.1, e⟩))
  filter_upwards [(eventually_lt_nhds (half_pos hε)).prod_nhds ((hO.eventually_mem ⟨h1 hyN, hNU hyN⟩).and
    (Metric.tendsto_nhds.1 (hπ.tendsto y) _ (half_pos hε)))] with x hx V hV hc hxV hr
  refine hP V hV (.trans (hc.subset_left_of_subset_union hO hO' (hOO.mono_left inter_subset_left)
    (fun v hv => by_contra fun h => hball ?_ ⟨v, ⟨hV hv, h⟩, rfl⟩) ⟨_, hxV, hx.2.1⟩) fun v hv => interior_subset hv.2) hc
  exact Metric.mem_ball.2 (by linarith [hr v hv, dist_triangle (π v) (π x.2) (π y), hx.1, hx.2.2])

end topology

theorem exists_diagonal_function {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    {u : Set R} (hu : Submodule.span R (KaehlerDifferential.D k R '' u) = ⊤) :
    ∃ S : Finset (R × R), ∑ x ∈ S, x.1 * x.2 = 1 ∧ ∀ φ ψ : R →+* ℂ,
      (∀ c, φ (algebraMap k R c) = ψ (algebraMap k R c)) → EqOn φ ψ u → ∑ x ∈ S, φ x.1 * ψ x.2 ≠ 0 → φ = ψ := by
  let A := Algebra.adjoin k u
  have : Algebra.FiniteType A R := .of_restrictScalars_finiteType k A R
  have h0 : KaehlerDifferential.map k A R R = 0 := LinearMap.ext_on hu <| by
    rintro _ ⟨f, hf, rfl⟩
    rw [KaehlerDifferential.map_D]
    exact (KaehlerDifferential.D A R).map_algebraMap ⟨f, Algebra.subset_adjoin hf⟩
  have : Algebra.FormallyUnramified A R := ⟨subsingleton_of_forall_eq 0 <|
    (KaehlerDifferential.map_surjective k A R).forall.2 fun x => by simp [h0]⟩
  obtain ⟨e, h1, h2⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct.1 this
  obtain ⟨S, rfl⟩ := e.exists_finset
  refine ⟨S, by simpa using h2, fun φ ψ hk he hne => RingHom.ext fun f => ?_⟩
  let _ : Algebra A ℂ := (φ.comp (algebraMap A R)).toAlgebra
  have hA : ∀ f ∈ A, φ f = ψ f := fun f hf => by
    induction hf using Algebra.adjoin_induction with
    | mem _ h => exact he h
    | algebraMap c => exact hk c
    | add _ _ _ _ h h' => rw [map_add, map_add, h, h']
    | mul _ _ _ _ h h' => rw [map_mul, map_mul, h, h']
  have := congrArg (Algebra.TensorProduct.productMap (⟨φ, fun _ => rfl⟩ : R →ₐ[A] ℂ)
    (⟨ψ, fun c => (hA c c.2).symm⟩ : R →ₐ[A] ℂ)) (h1 f)
  simp only [map_mul, map_sub, map_sum, map_zero, map_one, Algebra.TensorProduct.productMap_apply_tmul, one_mul,
    mul_one, mul_eq_zero, sub_eq_zero] at this
  exact (this.resolve_right hne).symm

variable {F : Type} [Field F] [Algebra Qbar F] {ι : Qbar →+* ℂ} {K K' : IntermediateField Qbar F} {t : Set F}
  {s f : F} {R R' : Subalgebra Qbar F} {v v' c : F → ℂ} {r : ℝ} {z z' x x' : Point F}

variable (ι R) in
structure IsHomOn (v : F → ℂ) : Prop where
  map_algebraMap : ∀ c, v (algebraMap Qbar F c) = ι c
  map_add : ∀ f ∈ R, ∀ g ∈ R, v (f + g) = v f + v g
  map_mul : ∀ f ∈ R, ∀ g ∈ R, v (f * g) = v f * v g

theorem isHomOn_point (h : R ≤ z.subalgebra) : IsHomOn ι R fun f => ι (z f) :=
  ⟨by simp, fun _ hf _ hg => by rw [z.value_add (h hf) (h hg), map_add],
    fun _ hf _ hg => by rw [z.value_mul (h hf) (h hg), map_mul]⟩

namespace IsHomOn

def toRingHom (h : IsHomOn ι R v) : R →+* ℂ where
  toFun f := v f
  map_one' := by simpa using h.map_algebraMap 1
  map_zero' := by simpa using h.map_algebraMap 0
  map_add' f g := h.map_add _ f.2 _ g.2
  map_mul' f g := h.map_mul _ f.2 _ g.2

theorem mono (h : IsHomOn ι R' v) (hR : R ≤ R') : IsHomOn ι R v :=
  ⟨h.1, fun _ hf _ hg => h.2 _ (hR hf) _ (hR hg), fun _ hf _ hg => h.3 _ (hR hf) _ (hR hg)⟩

theorem of_complexPoint {y : Hecke.ComplexPoint ι K t} (h : y.InChart s) : IsHomOn ι (chart K t s) y :=
  mono ⟨y.value_algebraMap, y.value_add, y.value_mul⟩ h.2

theorem indicator (h : IsHomOn ι R v) : IsHomOn ι R ((R : Set F).indicator v) :=
  ⟨by simp [h.1], fun f hf g hg => by simp [hf, hg, add_mem, h.2], fun f hf g hg => by simp [hf, hg, mul_mem, h.3]⟩

theorem isRoot (h : IsHomOn ι R' v) (hR : R ≤ R') (hf : f ∈ R') {P : Polynomial R}
    (hP : P.eval₂ (algebraMap R F) f = 0) : (P.map (h.mono hR).toRingHom).IsRoot (v f) := by
  have : P.eval₂ (Subalgebra.inclusion hR).toRingHom ⟨f, hf⟩ = 0 :=
    Subtype.ext ((Polynomial.hom_eval₂ P _ R'.val.toRingHom _).trans hP)
  rw [Polynomial.IsRoot, Polynomial.eval_map, ← h.toRingHom.map_zero, ← this, Polynomial.hom_eval₂]
  rfl

theorem exists_lift (h : IsHomOn ι (chart K t s) v) (ht : IsLinearSystem K t) (hs : s ∈ t) (hK : K ≤ K') :
    ∃ v', IsHomOn ι (chart K' t s) v' ∧ ∀ f ∈ chart K t s, v' f = v f := by
  obtain ⟨y, ⟨hy, e⟩, -⟩ := Hecke.ComplexPoint.existsUnique_of_hom (ι := ι) ht hs h.toRingHom h.1
  obtain ⟨x, hx⟩ := y.exists_liesOver ht hK
  exact ⟨x, of_complexPoint ((Hecke.ComplexPoint.inChart_iff (ht.mono hK)).2
    ⟨hs, fun s' hs' => (hx _ (hy.2 (div_mem_chart ht hs hs'))).1⟩), fun f hf => (hx f (hy.2 hf)).2.trans (e ⟨f, hf⟩)⟩

end IsHomOn

variable (ι K t s c r) in
def abovePolydisc : Set (F → ℂ) :=
  {v | IsHomOn ι (chart K t s) v ∧ (∀ f ∉ chart K t s, v f = 0) ∧ ∀ s' ∈ t, ‖v (s' / s) - c (s' / s)‖ ≤ r}

variable (K t s) in
def onLevel (v : F → ℂ) : F → ℂ := (chart K t s : Set F).indicator v

theorem onLevel_apply (h : f ∈ chart K t s) : onLevel K t s v f = v f := indicator_of_mem h _

theorem onLevel_eq_iff : onLevel K t s v = onLevel K t s v' ↔ ∀ f ∈ chart K t s, v f = v' f :=
  ⟨fun h f hf => by simpa only [onLevel_apply hf] using congr($h f), fun h => indicator_congr h⟩

theorem onLevel_onLevel (h : K ≤ K') : onLevel K t s (onLevel K' t s v) = onLevel K t s v :=
  onLevel_eq_iff.2 fun _ hf => onLevel_apply (chart_mono h hf)

theorem onLevel_eq_self (h : v ∈ abovePolydisc ι K t s c r) : onLevel K t s v = v :=
  indicator_eq_self.2 (Function.support_subset_iff'.2 h.2.1)

theorem continuous_onLevel : Continuous (onLevel K t s) := continuous_pi fun f => by
  by_cases h : f ∈ chart K t s <;> simp [onLevel, h, continuous_apply, continuous_const]

section
variable (ht : IsLinearSystem K t) (hs : s ∈ t)
include ht hs

theorem onLevel_mem (h : IsHomOn ι (chart K t s) v) (hr : ∀ s' ∈ t, ‖v (s' / s) - c (s' / s)‖ ≤ r) :
    onLevel K t s v ∈ abovePolydisc ι K t s c r :=
  ⟨h.indicator, fun _ hf => indicator_of_notMem hf _,
    fun s' hs' => by rw [onLevel_apply (div_mem_chart ht hs hs')]; exact hr s' hs'⟩

theorem image_onLevel (hK : K ≤ K') : onLevel K t s '' abovePolydisc ι K' t s c r = abovePolydisc ι K t s c r := by
  refine Subset.antisymm (fun _ ⟨v, hv, e⟩ => e ▸ onLevel_mem ht hs (hv.1.mono (chart_mono hK)) hv.2.2) fun v hv => ?_
  obtain ⟨v', h, e⟩ := hv.1.exists_lift ht hs hK
  exact ⟨_, onLevel_mem (ht.mono hK) hs h fun s' hs' => e _ (div_mem_chart ht hs hs') ▸ hv.2.2 s' hs',
    by rw [onLevel_onLevel hK, onLevel_eq_iff.2 e, onLevel_eq_self hv]⟩

private theorem adjoin_div_le : Algebra.adjoin Qbar ((· / s) '' t) ≤ chart K t s :=
  Algebra.adjoin_le (image_subset_iff.2 fun _ => div_mem_chart ht hs)

theorem isCompact_abovePolydisc : IsCompact (abovePolydisc ι K t s c r) := by
  have hA := adjoin_div_le ht hs
  have h1 : ∀ f ∈ Algebra.adjoin Qbar ((· / s) '' t), ∃ b, ∀ v ∈ abovePolydisc ι K t s c r, ‖v f‖ ≤ b := fun f hf => by
    induction hf using Algebra.adjoin_induction with
    | mem _ h =>
      obtain ⟨s', h, rfl⟩ := h
      exact ⟨r + ‖c (s' / s)‖, fun v hv => by grw [← hv.2.2 s' h]; exact norm_le_norm_sub_add _ _⟩
    | algebraMap a => exact ⟨‖ι a‖, fun v hv => by rw [hv.1.1]⟩
    | add f g hf hg h h' =>
      exact ⟨_, fun v hv => hv.1.2 f (hA hf) g (hA hg) ▸ norm_add_le_of_le (h.choose_spec v hv) (h'.choose_spec v hv)⟩
    | mul f g hf hg h h' =>
      exact ⟨_, fun v hv => hv.1.3 f (hA hf) g (hA hg) ▸ norm_mul_le_of_le (h.choose_spec v hv) (h'.choose_spec v hv)⟩
  choose! b hb using h1
  have h2 (f : F) : ∃ b, ∀ v ∈ abovePolydisc ι K t s c r, ‖v f‖₊ ≤ b := by
    by_cases hf : f ∈ chart K t s
    · obtain ⟨P, hm, hP⟩ := (mem_chart.1 hf).2
      refine ⟨(Finset.range P.natDegree).sup (fun i => (b (P.coeff i)).toNNReal) + 1, fun v hv =>
        ((hv.1.isRoot hA hf hP).norm_lt_cauchyBound (hm.map _).ne_zero).le.trans ?_⟩
      rw [Polynomial.cauchyBound, (hm.map _).leadingCoeff, hm.natDegree_map, nnnorm_one, div_one, add_le_add_iff_right]
      exact Finset.sup_mono_fun fun i _ => by
        rw [Polynomial.coeff_map]
        exact NNReal.le_toNNReal_of_coe_le (hb _ (P.coeff i).2 v hv)
    · exact ⟨0, fun v hv => by simp [hv.2.1 f hf]⟩
  choose b hb using h2
  refine (isCompact_univ_pi fun f => isCompact_closedBall (0 : ℂ) (b f)).of_isClosed_subset
    (isClosed_of_closure_subset fun v hv => ?_) fun v hv f _ => mem_closedBall_zero_iff.2 (hb f v hv)
  have eq {a b : (F → ℂ) → ℂ} (h : ∀ v ∈ abovePolydisc ι K t s c r, a v = b v) (ha : Continuous a)
      (hb : Continuous b) : a v = b v := EqOn.closure h ha hb hv
  refine ⟨⟨fun a => eq (fun _ h => h.1.1 a) ?_ ?_, fun f hf g hg => ?_, fun f hf g hg => ?_⟩, fun f hf => ?_, fun s' hs' => ?_⟩
  · fun_prop
  · fun_prop
  · exact (eq (fun _ h => h.1.2 f hf g hg) (by fun_prop) (by fun_prop) :)
  · exact (eq (fun _ h => h.1.3 f hf g hg) (by fun_prop) (by fun_prop) :)
  · exact (eq (fun _ h => h.2.1 f hf) (by fun_prop) (by fun_prop) :)
  · exact closure_minimal (t := {v : F → ℂ | ‖v (s' / s) - c (s' / s)‖ ≤ r}) (fun _ h => h.2.2 s' hs')
      (isClosed_le (by fun_prop) continuous_const) hv

theorem subsingleton_of_isPreconnected {V : Set (F → ℂ)} (hV : V ⊆ abovePolydisc ι K t s c r) (hc : IsPreconnected V)
    (he : ∀ v ∈ V, ∀ v' ∈ V, ∀ s' ∈ t, v (s' / s) = v' (s' / s)) : V.Subsingleton := fun v hv v' hv' => by
  rw [← onLevel_eq_self (hV hv), ← onLevel_eq_self (hV hv'), onLevel_eq_iff]
  intro f hf
  have hA := adjoin_div_le ht hs
  obtain ⟨P, hm, hP⟩ := (mem_chart.1 hf).2
  refine (Polynomial.finite_setOfPred_isRoot (hm.map ((hV hv).1.mono hA).toRingHom).ne_zero).countable.isTotallyDisconnected
    _ (image_subset_iff.2 fun w hw => ?_) (hc.image _ (continuous_apply f).continuousOn) ⟨v, hv, rfl⟩ ⟨v', hv', rfl⟩
  suffices ((hV hw).1.mono hA).toRingHom = ((hV hv).1.mono hA).toRingHom from this ▸ (hV hw).1.isRoot hA hf hP
  ext ⟨g, hg⟩
  change w g = v g
  induction hg using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨s', h, rfl⟩ := h; exact he w hw v hv s' h
  | algebraMap a => rw [(hV hw).1.1, (hV hv).1.1]
  | add f g hf hg h h' => rw [(hV hw).1.2 f (hA hf) g (hA hg), (hV hv).1.2 f (hA hf) g (hA hg), h, h']
  | mul f g hf hg h h' => rw [(hV hw).1.3 f (hA hf) g (hA hg), (hV hv).1.3 f (hA hf) g (hA hg), h, h']

end

variable (ι K t s r z z') in
structure NearIn : Prop where
  left : z.InChart t s
  right : z'.InChart t s
  le_one : ∀ s' ∈ t, ‖ι (z (s' / s))‖ ≤ 1
  joined : ∃ V ⊆ abovePolydisc ι K t s (fun f => ι (z f)) r, IsPreconnected V ∧
    onLevel K t s (fun f => ι (z f)) ∈ V ∧ onLevel K t s (fun f => ι (z' f)) ∈ V

theorem Near.exists_nearIn (h : Near ι K t r z z') (ht : IsLinearSystem K t) : ∃ s ∈ t, NearIn ι K t s r z z' := by
  obtain ⟨s, V, hc, h1, h2, hb, hV⟩ := h
  have key {z : Point F} : (∃ y ∈ V, IsCentre y z) →
      z.InChart t s ∧ onLevel K t s (fun f => ι (z f)) ∈ (fun y => onLevel K t s y.value) '' V := fun ⟨y, hy, h⟩ =>
    have hs := (hV y hy).1
    ⟨⟨hs.1, fun s' hs' => (h _ (hs.2 (div_mem_chart ht hs.1 hs'))).1⟩, y, hy,
      onLevel_eq_iff.2 fun f hf => (h f (hs.2 hf)).2⟩
  have hs := (key h1).1.1
  refine ⟨s, hs, (key h1).1, (key h2).1, hb, (fun y => onLevel K t s y.value) '' V,
    image_subset_iff.2 fun y hy => onLevel_mem (c := fun f => ι (z f)) ht hs (.of_complexPoint (hV y hy).1) (hV y hy).2,
    hc.image _ (continuousOn_pi.2 fun f y hy => ContinuousAt.continuousWithinAt ?_), (key h1).2, (key h2).2⟩
  by_cases hf : f ∈ chart K t s
  · simpa only [onLevel_apply hf] using Hecke.ComplexPoint.continuousAt_value ((hV y hy).1.2 hf)
  · simp [onLevel, hf, continuousAt_const]

theorem NearIn.mono (h : NearIn ι K' t s r z z') (ht : IsLinearSystem K t) (hK : K ≤ K') : NearIn ι K t s r z z' := by
  obtain ⟨V, hV, hc, h1, h2⟩ := h.joined
  exact ⟨h.1, h.2, h.3, _, (image_mono hV).trans (image_onLevel ht h.1.1 hK).le,
    hc.image _ continuous_onLevel.continuousOn, ⟨_, h1, onLevel_onLevel hK⟩, _, h2, onLevel_onLevel hK⟩

theorem NearIn.congr (h : NearIn ι K t s r z z') (ht : IsLinearSystem K t) (hx : Point.SameCentre K t z x)
    (hx' : Point.SameCentre K t z' x') : NearIn ι K t s r x x' := by
  obtain ⟨V, hV, hc, h1, h2⟩ := h.joined
  rw [h.1.sameCentre_iff ht] at hx
  rw [h.2.sameCentre_iff ht] at hx'
  have e s' hs' := hx.2 (s' / s) (div_mem_chart ht h.1.1 hs')
  refine ⟨hx.1, hx'.1, fun s' hs' => e s' hs' ▸ h.3 s' hs', V, fun v hv => ⟨(hV hv).1, (hV hv).2.1, fun s' hs' => ?_⟩,
    hc, ?_, ?_⟩
  · simpa only [e s' hs'] using (hV hv).2.2 s' hs'
  · rwa [← onLevel_eq_iff.2 fun f hf => congrArg ι (hx.2 f hf)]
  · rwa [← onLevel_eq_iff.2 fun f hf => congrArg ι (hx'.2 f hf)]

theorem NearIn.of_levels {L : ℕ → IntermediateField Qbar F} (hL : Monotone L) (hK : ∀ f, f ∈ K ↔ ∃ n, f ∈ L n)
    (ht : ∀ n, IsLinearSystem (L n) t) (h : ∀ n, NearIn ι (L n) t s r z z') : NearIn ι K t s r z z' := by
  have le n : L n ≤ K := fun f hf => (hK f).2 ⟨n, hf⟩
  have hs := (h 0).1.1
  have mem {x : Point F} (hx : x.InChart t s)
      (h : onLevel (L 0) t s (fun f => ι (x f)) ∈ abovePolydisc ι (L 0) t s (fun f => ι (z f)) r) :
      onLevel K t s (fun f => ι (x f)) ∈ abovePolydisc ι K t s (fun f => ι (z f)) r :=
    onLevel_mem ((ht 0).mono (le 0)) hs (isHomOn_point hx.chart_le) fun s' hs' => by
      simpa only [onLevel_apply (div_mem_chart (ht 0) hs hs')] using h.2.2 s' hs'
  obtain ⟨_, hV₀, -, ha, hb⟩ := (h 0).joined
  replace ha := mem (h 0).1 (hV₀ ha)
  replace hb := mem (h 0).2 (hV₀ hb)
  refine ⟨(h 0).1, (h 0).2, (h 0).3, _, connectedComponentIn_subset _ _, isPreconnected_connectedComponentIn,
    mem_connectedComponentIn ha, by_contra fun hne => ?_⟩
  obtain ⟨N, N', hN, hN', hd, hun, haN, hbN⟩ := exists_compact_partition
    (isCompact_abovePolydisc ((ht 0).mono (le 0)) hs) ha isOpen_compl_singleton (subset_compl_singleton_iff.2 hne)
  obtain ⟨n, hn⟩ := (hN.prod hN').elim_directed_cover (fun n => {x | onLevel (L n) t s x.1 ≠ onLevel (L n) t s x.2})
    (fun n => isOpen_ne_fun continuous_onLevel.fst' continuous_onLevel.snd')
    (fun x hx => mem_iUnion.2 <| not_forall.1 fun e => hd.ne_of_mem hx.1 hx.2 <| by
      rw [← onLevel_eq_self (hun.le (.inl hx.1)), ← onLevel_eq_self (hun.le (.inr hx.2)), onLevel_eq_iff]
      exact fun f hf => ((hK f).1 hf.1).elim fun n hn => onLevel_eq_iff.1 (e n) f ⟨hn, hf.2⟩)
    (Monotone.directed_le fun m n hmn x hx e => hx <| onLevel_eq_iff.2 fun f hf =>
      onLevel_eq_iff.1 e f (chart_mono (hL hmn) hf))
  obtain ⟨V, hV, hc, h1, h2⟩ := (h n).joined
  rw [← image_onLevel (ht n) hs (le n), ← hun, image_union] at hV
  obtain ⟨_, -, ⟨v, hv, e⟩, v', hv', rfl⟩ := isPreconnected_closed_iff.1 hc _ _ (hN.image continuous_onLevel).isClosed
    (hN'.image continuous_onLevel).isClosed hV ⟨_, h1, _, haN, onLevel_onLevel (le n)⟩
    ⟨_, h2, _, (hun.ge hb).resolve_left fun h => hbN h rfl, onLevel_onLevel (le n)⟩
  exact hn (mk_mem_prod hv hv') e

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
