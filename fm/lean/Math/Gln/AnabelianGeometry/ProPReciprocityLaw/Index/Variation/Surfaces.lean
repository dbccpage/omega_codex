import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Continuation
open Filter Topology Metric Set

variable {X Y V V' J : Type} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V'] {p : X → ℂ} {Z : Finset ℂ} {B B' : Set ℂ}
  {s s' : ℂ → X} {x : X} {z w : ℂ} {r : ℝ}

def IsSheet (p : X → ℂ) (B : Set ℂ) (s : ℂ → X) : Prop := ContinuousOn s B ∧ ∀ w ∈ B, p (s w) = w

theorem IsSheet.mono (h : IsSheet p B s) (hB : B' ⊆ B) : IsSheet p B' s :=
  ⟨h.1.mono hB, fun w hw => h.2 w (hB hw)⟩

theorem IsSheet.subtype (h : IsSheet p B s) {S : Set X} (hS : MapsTo s B S) (x : S) (hx : s z = x) :
    ∃ s' : ℂ → S, IsSheet (fun y : S => p y) B s' ∧ s' z = x := by
  classical
  refine ⟨fun w => if h : s w ∈ S then ⟨_, h⟩ else x, ⟨?_, fun w hw => ?_⟩, by simp [hx]⟩
  · exact IsInducing.subtypeVal.continuousOn_iff.2 (h.1.congr fun w hw => by simp [hS hw])
  · simp [hS hw, h.2 w hw]

structure IsUnbranched (Z : Finset ℂ) (p : X → ℂ) : Prop where
  continuous : Continuous p
  exists_injOn : ∀ x, ∃ U ∈ 𝓝 x, InjOn p U
  notMem : ∀ x, p x ∉ Z
  exists_radius : ∀ z ∉ Z, ∃ r > 0, ∀ x, p x ∈ ball z r → ∃ s, IsSheet p (ball z r) s ∧ s (p x) = x

theorem isUnbranched_val (Z : Finset ℂ) : IsUnbranched Z fun z : {z // z ∉ Z} => z.val where
  continuous := continuous_subtype_val
  exists_injOn _ := ⟨univ, univ_mem, Subtype.val_injective.injOn⟩
  notMem z := z.2
  exists_radius z hz :=
    let ⟨r, hr, h⟩ := Metric.isOpen_iff.1 Z.finite_toSet.isClosed.isOpen_compl z hz
    ⟨r, hr, fun x _ => IsSheet.subtype (p := id) (s := id) ⟨continuousOn_id, fun _ _ => rfl⟩ h x rfl⟩

namespace IsUnbranched
variable (hp : IsUnbranched Z p)
include hp

theorem exists_sheet (x : X) : ∃ B ∈ 𝓝 (p x), ∃ s, IsSheet p B s ∧ s (p x) = x :=
  let ⟨_, hr, h⟩ := hp.exists_radius _ (hp.notMem x)
  ⟨_, ball_mem_nhds _ hr, h x (mem_ball_self hr)⟩

theorem eventually_sheet (h : IsSheet p B s) (hB : B ∈ 𝓝 (p x)) (hx : s (p x) = x) :
    ∀ᶠ y in 𝓝 x, s (p y) = y := by
  obtain ⟨U, hU, hi⟩ := hp.exists_injOn x
  have hs := (h.1.continuousAt hB).tendsto.comp (hp.continuous.tendsto x)
  rw [hx] at hs
  filter_upwards [hU, hs hU, hp.continuous.tendsto x hB] with y a b c using hi b a (h.2 _ c)

theorem map_nhds (x : X) : map p (𝓝 x) = 𝓝 (p x) := by
  obtain ⟨B, hB, s, h, hx⟩ := hp.exists_sheet x
  have hs := (h.1.continuousAt hB).tendsto
  rw [hx] at hs
  exact le_antisymm (hp.continuous.tendsto x) (le_map_of_right_inverse (mem_of_superset hB h.2) hs)

theorem weaklyLocallyCompactSpace : WeaklyLocallyCompactSpace X := by
  refine ⟨fun x => ?_⟩
  obtain ⟨B, hB, s, h, hx⟩ := hp.exists_sheet x
  obtain ⟨K, hK, hKB, hc⟩ := local_compact_nhds hB
  refine ⟨s '' K, hc.image_of_continuousOn (h.1.mono hKB), ?_⟩
  filter_upwards [hp.eventually_sheet h hB hx, hp.continuous.tendsto x hK] with y a b using ⟨_, b, a⟩

variable [T2Space X]

theorem eqOn (h : IsSheet p (ball z r) s) (h' : IsSheet p (ball z r) s') (hw : w ∈ ball z r)
    (e : s w = s' w) : EqOn s s' (ball z r) :=
  (T2Space.isSeparatedMap p).eqOn_of_comp_eqOn (isLocallyInjective_iff_nhds.2 hp.exists_injOn)
    (convex_ball z r).isPreconnected h.1 h'.1 (fun u hu => (h.2 u hu).trans (h'.2 u hu).symm) hw e

theorem exists_sheets (hz : z ∉ Z) : ∃ r > 0, ∃ S : X → ℂ → X,
    (∀ x, p x = z → IsSheet p (ball z r) (S x) ∧ S x z = x) ∧
    ∀ y, p y ∈ ball z r → ∃ x, p x = z ∧ S x (p y) = y := by
  obtain ⟨r, hr, h⟩ := hp.exists_radius z hz
  choose! S hS e using h
  have h0 : z ∈ ball z r := mem_ball_self hr
  have key (x) (hx : p x = z) : IsSheet p (ball z r) (S x) ∧ S x z = x := by
    subst hx
    exact ⟨hS x h0, e x h0⟩
  refine ⟨r, hr, S, key, fun y hy => ?_⟩
  have hx := (hS y hy).2 z h0
  exact ⟨_, hx, (hp.eqOn (key _ hx).1 (hS y hy) h0 (key _ hx).2 hy).trans (e y hy)⟩

theorem isCoveringMap : IsCoveringMap fun x => (⟨p x, hp.notMem x⟩ : {z // z ∉ Z}) := by
  intro z
  obtain ⟨r, hr, S, hS, h⟩ := hp.exists_sheets z.2
  choose! c hc e using h
  have uniq {x} (hx : p x = z) {y} (hy : p y ∈ ball z.1 r) (h : S x (p y) = y) : c y = x := by
    rw [← (hS x hx).2, ← (hS _ (hc y hy)).2]
    exact hp.eqOn (hS _ (hc y hy)).1 (hS x hx).1 hy ((e y hy).trans h.symm) (mem_ball_self hr)
  have : DiscreteTopology {x // p x = z} := discreteTopology_iff_singleton_mem_nhds.2 fun x => by
    obtain ⟨U, hU, hi⟩ := hp.exists_injOn x
    filter_upwards [continuous_subtype_val.tendsto x hU] with y hy
    exact Subtype.ext (hi hy (mem_of_mem_nhds hU) (y.2.trans x.2.symm))
  have ho := (isOpen_ball (x := z.1) (ε := r)).preimage hp.continuous
  have cont : ContinuousOn c (p ⁻¹' ball z.1 r) := fun y hy => by
    refine (continuousAt_const (y := c y) |>.congr ?_).continuousWithinAt
    filter_upwards [hp.eventually_sheet (hS _ (hc y hy)).1 (isOpen_ball.mem_nhds hy) (e y hy),
      ho.mem_nhds hy] with u a b using (uniq (hc y hy) b a).symm
  have mem (x : {x // p x = z}) {w} (hw : w ∈ ball z.1 r) : p (S x w) ∈ ball z.1 r := by
    rwa [(hS x x.2).1.2 w hw]
  have := hp.continuous
  refine IsEvenlyCovered.to_isEvenlyCovered_preimage (I := {x // p x = z}) ⟨‹_›, Subtype.val ⁻¹' ball z.1 r,
    mem_ball_self hr, isOpen_ball.preimage continuous_subtype_val, ho, {
      toFun y := (⟨⟨p y, hp.notMem y⟩, y.2⟩, ⟨c y, hc y y.2⟩)
      invFun q := ⟨S q.2 q.1, mem q.2 q.1.2⟩
      left_inv y := Subtype.ext (e y y.2)
      right_inv q := ?_
      continuous_toFun := .prodMk (by fun_prop) (.subtype_mk
        (cont.comp_continuous continuous_subtype_val fun y => y.2) _)
      continuous_invFun := continuous_prod_of_discrete_right.2 fun x => .subtype_mk
        ((hS x x.2).1.1.comp_continuous (by fun_prop) fun w => w.2) _ }, fun _ => rfl⟩
  have h := (hS _ q.2.2).1.2 _ q.1.2
  ext
  exacts [h, uniq q.2.2 (mem q.2 q.1.2) (by rw [h])]

end IsUnbranched

def IsHolomorphic (p : X → ℂ) (f : X → V) : Prop :=
  ∀ x, ∃ F, AnalyticAt ℂ F (p x) ∧ ∀ᶠ y in 𝓝 x, f y = F (p y)

theorem isHolomorphic_self : IsHolomorphic p p := fun _ => ⟨id, analyticAt_id, .of_forall fun _ => rfl⟩

namespace IsHolomorphic
variable {f : X → V} {f' : X → V'}

theorem comp (h : IsHolomorphic p f) {G : V → V'} (hG : ∀ x, AnalyticAt ℂ G (f x)) :
    IsHolomorphic p fun x => G (f x) := fun x =>
  let ⟨F, hF, e⟩ := h x
  ⟨G ∘ F, (hG x).comp_of_eq hF e.self_of_nhds.symm, e.mono fun _ => congrArg G⟩

theorem prod (h : IsHolomorphic p f) (h' : IsHolomorphic p f') : IsHolomorphic p fun x => (f x, f' x) := fun x =>
  let ⟨⟨_, hF, e⟩, _, hF', e'⟩ := And.intro (h x) (h' x)
  ⟨_, hF.prod hF', EventuallyEq.prodMk e e'⟩

theorem pi [Fintype J] {f : X → J → V} (h : ∀ j, IsHolomorphic p (f · j)) : IsHolomorphic p f := fun x => by
  choose F hF e using fun j => h j x
  exact ⟨_, .pi hF, (eventually_all.2 e).mono fun _ => funext⟩

theorem apply [Fintype J] {f : X → J → V} (h : IsHolomorphic p f) (j : J) : IsHolomorphic p (f · j) :=
  h.comp fun _ => analyticAt_pi_iff.1 analyticAt_id j

theorem comp_right (h : IsHolomorphic p f) {π : Y → X} (hπ : Continuous π) :
    IsHolomorphic (fun y => p (π y)) fun y => f (π y) := fun y =>
  (h (π y)).imp fun _ => And.imp_right (hπ.tendsto y).eventually

theorem continuous (h : IsHolomorphic p f) (hp : Continuous p) : Continuous f :=
  continuous_iff_continuousAt.2 fun x =>
    let ⟨_, hF, e⟩ := h x
    (hF.continuousAt.comp hp.continuousAt).congr (EventuallyEq.symm e)

theorem analyticOnNhd (h : IsHolomorphic p f) (hs : IsSheet p (ball z r) s) :
    AnalyticOnNhd ℂ (fun w => f (s w)) (ball z r) := fun w hw => by
  obtain ⟨F, hF, e⟩ := h (s w)
  rw [hs.2 w hw] at hF
  refine hF.congr ?_
  filter_upwards [(hs.1.continuousAt (isOpen_ball.mem_nhds hw)).eventually e, isOpen_ball.mem_nhds hw]
    with u a b
  rw [a, hs.2 u b]

theorem eq_zero [ConnectedSpace X] (h : IsHolomorphic p f) (hp : IsUnbranched Z p)
    (h0 : ∀ᶠ y in 𝓝 x, f y = 0) (y : X) : f y = 0 := by
  suffices IsClosed {x | ∀ᶠ y in 𝓝 x, f y = 0} from Eventually.self_of_nhds (p := (f · = 0))
    (eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨this, isOpen_setOfPred_eventually_nhds⟩ ⟨x, h0⟩) y)
  refine isClosed_iff_frequently.2 fun x hx => ?_
  obtain ⟨F, hF, e⟩ := h x
  rcases hF.eventually_eq_zero_or_eventually_ne_zero with k | k
  · exact EventuallyEq.trans e ((hp.continuous.tendsto x).eventually k)
  obtain ⟨y, a, b⟩ := (hx.and_eventually
    (e.and ((hp.continuous.tendsto x).eventually (eventually_nhdsWithin_iff.1 k))).eventually_nhds).exists
  have : {p x} ∈ map p (𝓝 y) := (a.out.and b).mono fun u h => not_not.1 fun k => h.2.2 k (h.2.1 ▸ h.1)
  rw [hp.map_nhds] at this
  exact (infinite_of_mem_nhds _ this (finite_singleton _)).elim

end IsHolomorphic

theorem IsUnbranched.exists_eq_zero [T2Space X] [ConnectedSpace X] [Countable J] (hp : IsUnbranched Z p)
    {f : J → X → V} (hf : ∀ j, IsHolomorphic p (f j)) (h : ∀ x, ∃ j, f j x = 0) : ∃ j, ∀ x, f j x = 0 := by
  have := hp.weaklyLocallyCompactSpace
  obtain ⟨j, x, hx⟩ := nonempty_interior_of_iUnion_of_closed (f := fun j => {x | f j x = 0})
    (fun j => isClosed_eq ((hf j).continuous hp.continuous) continuous_const) (iUnion_eq_univ_iff.2 h)
  exact ⟨j, (hf j).eq_zero hp (mem_interior_iff_mem_nhds.1 hx)⟩

structure IsMultivalued (p : X → ℂ) (A : X → Set V) : Prop where
  branch : ∀ x, ∀ a ∈ A x, ∃ F, AnalyticAt ℂ F (p x) ∧ ∀ᶠ q in 𝓝 (x, a), q.2 ∈ A q.1 → q.2 = F (p q.1)
  extend : ∀ x, ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ a ∈ A y, ∃ f : X → V, ContinuousOn f N ∧ f y = a ∧ ∀ u ∈ N, f u ∈ A u

def surface (A : X → Set V) (q : X × V) : Set (X × V) := connectedComponentIn {q | q.2 ∈ A q.1} q

variable {A : X → Set V} {q : X × V}

omit [NormedSpace ℂ V] in
theorem snd_mem (y : surface A q) : y.1.2 ∈ A y.1.1 := connectedComponentIn_subset {q : X × V | q.2 ∈ A q.1} _ y.2

omit [NormedSpace ℂ V] in
theorem mem_surface (h : q.2 ∈ A q.1) : q ∈ surface A q := mem_connectedComponentIn h

omit [NormedSpace ℂ V] in
theorem connectedSpace_surface (h : q.2 ∈ A q.1) : ConnectedSpace (surface A q) :=
  Subtype.connectedSpace (isConnected_connectedComponentIn_iff.2 h)

omit [NormedSpace ℂ V] in
theorem mapsTo_surface {S : Set Y} (hS : IsPreconnected S) {f : Y → X × V} (hf : ContinuousOn f S)
    (h : ∀ y ∈ S, (f y).2 ∈ A (f y).1) {y} (hy : y ∈ S) (hq : f y ∈ surface A q) :
    MapsTo f S (surface A q) := by
  rw [surface, connectedComponentIn_eq hq, mapsTo_iff_image_subset]
  exact (hS.image f hf).subset_connectedComponentIn (mem_image_of_mem f hy) (image_subset_iff.2 h)

namespace IsMultivalued

theorem pi [Fintype J] {A : J → X → Set V} (h : ∀ j, IsMultivalued p (A j)) :
    IsMultivalued p fun x => {a : J → V | ∀ j, a j ∈ A j x} where
  branch x a ha := by
    choose F hF e using fun j => (h j).branch x _ (ha j)
    have c (j) : Continuous fun q : X × (J → V) => (q.1, q.2 j) := by fun_prop
    exact ⟨_, .pi hF, (eventually_all.2 fun j => ((c j).tendsto (x, a)).eventually (e j)).mono
      fun q h k => funext fun j => h j (k j)⟩
  extend x := by
    choose N hN H using fun j => (h j).extend x
    refine ⟨⋂ j, N j, iInter_mem.2 hN, fun y hy a ha => ?_⟩
    choose f hf e k using fun j => H j y (mem_iInter.1 hy j) _ (ha j)
    exact ⟨fun u j => f j u, continuousOn_pi.2 fun j => (hf j).mono (iInter_subset _ _), funext e,
      fun u hu j => k j u (mem_iInter.1 hu j)⟩

theorem isHolomorphic (h : IsMultivalued p A) (q : X × V) :
    IsHolomorphic (fun y : surface A q => p y.1.1) fun y => y.1.2 := fun y =>
  let ⟨F, hF, e⟩ := h.branch _ _ (snd_mem y)
  ⟨F, hF, ((continuous_subtype_val.tendsto y).eventually e).mono fun u h => h (snd_mem u)⟩

theorem isUnbranched [T2Space X] (h : IsMultivalued p A) (hp : IsUnbranched Z p)
    (hfin : ∀ z, {x | p x = z}.Finite) (q : X × V) : IsUnbranched Z fun y : surface A q => p y.1.1 where
  continuous := hp.continuous.comp continuous_subtype_val.fst
  exists_injOn y := by
    obtain ⟨⟨U, hU, hi⟩, F, -, e⟩ := And.intro (hp.exists_injOn y.1.1) (h.isHolomorphic q y)
    exact ⟨_, inter_mem e (continuous_subtype_val.fst.tendsto y hU), fun a ha b hb k =>
      Subtype.ext (Prod.ext (hi ha.2 hb.2 k) (ha.1.out.trans ((congrArg F k).trans hb.1.out.symm)))⟩
  notMem _ := hp.notMem _
  exists_radius z hz := by
    obtain ⟨R, hR, S, hS, hcov⟩ := hp.exists_sheets hz
    choose N hN H using h.extend
    have : ∀ᶠ w in 𝓝 z, ∀ x ∈ {x | p x = z}, S x w ∈ N x := (hfin z).eventually_all.2 fun x hx =>
      ((hS x hx).1.1.continuousAt (ball_mem_nhds z hR)).eventually_mem (by rw [(hS x hx).2]; exact hN x)
    obtain ⟨r, hr, k⟩ := eventually_nhds_iff_ball.1 (this.and (ball_mem_nhds z hR))
    refine ⟨r, hr, fun y hy => ?_⟩
    obtain ⟨x, hx, e⟩ := hcov _ (k _ hy).2
    have hs : IsSheet p (ball z r) (S x) := (hS x hx).1.mono fun w hw => (k w hw).2
    have hN : MapsTo (S x) (ball z r) (N x) := fun w hw => (k w hw).1 x hx
    obtain ⟨f, hf, e', hA⟩ := H x y.1.1 (e ▸ hN hy) _ (snd_mem y)
    have c := hs.1.prodMk (hf.comp hs.1 hN)
    have e'' : (S x (p y.1.1), (f ∘ S x) (p y.1.1)) = y := by simp [e, e']
    exact IsSheet.subtype (p := fun q : X × V => p q.1) ⟨c, hs.2⟩ (mapsTo_surface
      (convex_ball z r).isPreconnected c (fun w hw => hA _ (hN hw)) hy (e''.symm ▸ y.2)) y e''

end IsMultivalued

end MainClauses.AnabelianReciprocity.ProP.Index.Continuation
