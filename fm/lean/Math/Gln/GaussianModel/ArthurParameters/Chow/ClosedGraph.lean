import Gln.GaussianModel.ArthurParameters.Chow.SectionRatio
import Gln.GaussianModel.Ramanujan.Variety.Dimension.FibreDimension
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Chow
open RamanujanBound Variety Set
open Function (Injective Surjective Bijective Exact)
variable {k : Type} [Field k] [IsAlgClosed k] {X X' Y W : Variety k} [X.Projective] [X'.Projective] [Y.Projective] [W.Projective]
  {S S' : Set Y.Point} {T : Set X.Point} {U : Set W.Point} {f f₂ : Y.Point → X.Point} {f' : Y.Point → X'.Point} {h : W.Point → Y.Point}
  {y y' : Y.Point} {w : W.Point} {z z' : (Y.prod X).Point}

theorem mem_of_closed (c : IsClosed S) (h : ∀ y' ≥ y, IsMax y' → y' ∈ S) : y ∈ S :=
  by_contra fun n => have ⟨_, l, m, n⟩ := Point.exists_isMax_mem c.isOpen_compl n; n (h _ l m)

theorem exists_closed_over (p : Map W Y) [p.Linear] (l : p.pt w ≤ y) (c : IsMax y) : ∃ u ≥ w, IsMax u ∧ p.pt u = y := by
  obtain ⟨v, a, rfl⟩ := p.exists_ge l
  obtain ⟨u, b, m⟩ := v.exists_isMax
  exact ⟨u, a.trans b, m, c.eq_of_ge (p.pt_mono b)⟩

@[simp] theorem fst_pt_pair (p : Map W Y) (q : Map W X) [p.Linear] [q.Linear] (w) : (Y.fst X).pt ((p.pair q).pt w) = p.pt w := by rw [← Map.pt_comp, Map.fst_pair]
@[simp] theorem snd_pt_pair (p : Map W Y) (q : Map W X) [p.Linear] [q.Linear] (w) : (Y.snd X).pt ((p.pair q).pt w) = q.pt w := by rw [← Map.pt_comp, Map.snd_pair]

theorem pt_pair (p : Map W Y) (q : Map W X) [p.Linear] [q.Linear] (c : IsMax w) : (p.pair q).pt w = (p.pt w).prod (q.pt w) := by
  simpa using (Point.prod_pt ((p.pair q).isMax_pt c)).symm

def OnGraph (f : Y.Point → X.Point) (z : (Y.prod X).Point) : Prop := ∀ u ≥ z, IsMax u → (Y.snd X).pt u = f ((Y.fst X).pt u)

theorem onGraph_pair (p : Map W Y) (q : Map W X) [p.Linear] [q.Linear] (h : ∀ u ≥ w, IsMax u → q.pt u = f (p.pt u)) : OnGraph f ((p.pair q).pt w) := fun _ l c => by
  obtain ⟨u, a, b, rfl⟩ := exists_closed_over _ l c
  simpa using h u a b

namespace OnGraph

theorem mono (g : OnGraph f z) (l : z ≤ z') : OnGraph f z' := fun u m => g u (l.trans m)

theorem le (g : OnGraph f z) (g' : OnGraph f z') (l : (Y.fst X).pt z ≤ (Y.fst X).pt z') : z ≤ z' := mem_of_closed isClosed_Ici fun u a c => by
  obtain ⟨v, b, d, e⟩ := exists_closed_over (Y.fst X) (l.trans (Map.pt_mono _ a)) (Map.isMax_pt _ c)
  rwa [← Point.prod_pt c, g' u a c, ← e, ← g v b d, Point.prod_pt d]

theorem unique (g : OnGraph f z) (g' : OnGraph f z') (e : (Y.fst X).pt z = (Y.fst X).pt z') : z = z' := (g.le g' e.le).antisymm (g'.le g e.ge)
theorem dim (g : OnGraph f z) : ((Y.fst X).pt z).dim = z.dim := (Map.dim_pt_eq_iff _).2 fun _ l => (g.mono l).unique g

end OnGraph

theorem exists_onGraph {Γ : Set (Y.prod X).Point} (c : IsClosed Γ) (mem : ∀ y' ≥ y, IsMax y' → y'.prod (f y') ∈ Γ)
    (one : ∀ y' ≥ y, IsMax y' → ∀ x, IsMax x → y'.prod x ∈ Γ → x = f y') : ∃ z, OnGraph f z ∧ (Y.fst X).pt z = y := by
  obtain ⟨z, m, rfl⟩ := mem_of_closed ((Y.fst X).isClosedMap Γ c) fun y' l c => ⟨_, mem y' l c, by simp⟩
  exact ⟨z, fun u l d => one _ (Map.pt_mono _ l) (Map.isMax_pt _ d) _ (Map.isMax_pt _ d) ((Point.prod_pt d).symm ▸ Point.mem_of_isClosed c m l), rfl⟩

open Classical in
def extend (f : Y.Point → X.Point) (y : Y.Point) : X.Point := if h : ∃ z, OnGraph f z ∧ (Y.fst X).pt z = y then (Y.snd X).pt h.choose else f y

theorem OnGraph.extend (g : OnGraph f z) : (Y.snd X).pt z = extend f ((Y.fst X).pt z) := by
  unfold Chow.extend
  split_ifs with h
  exacts [congrArg _ (g.unique h.choose_spec.1 h.choose_spec.2.symm), absurd ⟨z, g, rfl⟩ h]

theorem extend_of_isMax (f : Y.Point → X.Point) (c : IsMax y) : extend f y = f y := by
  by_cases h : ∃ z, OnGraph f z ∧ (Y.fst X).pt z = y
  · obtain ⟨z, g, rfl⟩ := h
    exact g.extend.symm.trans (g z le_rfl (Point.dim_eq_zero.1 (g.dim ▸ Point.dim_eq_zero.2 c)))
  · simp only [extend, h, ↓reduceDIte]

theorem isMap_extend (u : IsUpperSet S) (h : ∀ y ∈ S, ∃ z, OnGraph f z ∧ (Y.fst X).pt z = y) : IsMap S (extend f) :=
  ⟨u, fun y m => (h y m).imp fun _ g => ⟨g.2, fun _ l => (g.1.mono l).extend⟩⟩

theorem isMap (f : Map Y X) [f.Linear] (u : IsUpperSet S) : IsMap S f.pt := ⟨u, fun y _ => ⟨((Map.id Y).pair f).pt y, by simp, fun _ l => by
  obtain ⟨_, -, rfl⟩ := Map.exists_ge _ l; simp⟩⟩

theorem isLift (f : Map Y X) [f.Linear] (u : IsUpperSet S) : IsLift S f.pt f.deg (·.map f) := ⟨isMap f u, by simp, fun s => isSection_form S (f.form s)⟩

theorem isMap_id (u : IsUpperSet S) : IsMap S id := (funext Map.pt_id : (Map.id Y).pt = id) ▸ isMap _ u

theorem exists_isMap [Nonempty X.Point] (u : IsUpperSet S) {Γ : Set (Y.prod X).Point} (c : IsClosed Γ) (one : ∀ y ∈ S, IsMax y → ∃! x, IsMax x ∧ y.prod x ∈ Γ) :
    ∃ f, IsMap S f ∧ ∀ y ∈ S, IsMax y → y.prod (f y) ∈ Γ := by
  choose! f a b using one
  exact ⟨extend f, isMap_extend u fun y m => exists_onGraph c (fun _ l c => (a _ (u l m) c).2) fun _ l c x d g => b _ (u l m) c x ⟨d, g⟩,
    fun y m c => (extend_of_isMax f c).symm ▸ (a y m c).2⟩

def pair (f : Y.Point → X.Point) (f' : Y.Point → X'.Point) : Y.Point → (X.prod X').Point := extend fun y => (f y).prod (f' y)

def graph (S : Set Y.Point) (f : Y.Point → X.Point) : Set (Y.prod X).Point := {z | (Y.fst X).pt z ∈ S ∧ OnGraph f z}

namespace IsMap

theorem mono (m : IsMap S f) (u : IsUpperSet S') (l : S' ⊆ S) : IsMap S' f := ⟨u, fun y a => m.2 y (l a)⟩

theorem exists_graph (m : IsMap S f) (a : y ∈ S) : ∃ z, OnGraph f z ∧ (Y.fst X).pt z = y := (m.2 y a).imp fun _ h => ⟨fun u l _ => h.2 u l, h.1⟩

theorem snd_eq (m : IsMap S f) (g : z ∈ Chow.graph S f) : (Y.snd X).pt z = f ((Y.fst X).pt z) :=
  have ⟨_, e, h⟩ := m.2 _ g.1; h z (OnGraph.le (fun u l _ => h u l) g.2 e.le)

theorem isUpperSet_graph (m : IsMap S f) : IsUpperSet (Chow.graph S f) := fun _ _ l g => ⟨m.1 (Map.pt_mono _ l) g.1, g.2.mono l⟩

theorem eq_extend (m : IsMap S f) (e : ∀ y ∈ S, IsMax y → f y = f₂ y) : EqOn f (extend f₂) S := fun y a => by
  obtain ⟨z, g, rfl⟩ := m.exists_graph a
  exact (m.snd_eq ⟨a, g⟩).symm.trans (OnGraph.extend fun u l c => (g u l c).trans (e _ (m.1 (Map.pt_mono _ l) a) (Map.isMax_pt _ c)))

theorem eqOn (m : IsMap S f) (n : IsMap S f₂) (e : ∀ y ∈ S, IsMax y → f y = f₂ y) : EqOn f f₂ S := (m.eq_extend e).trans (n.eq_extend fun _ _ _ => rfl).symm

theorem congr (m : IsMap S f) (e : EqOn f f₂ S) : IsMap S f₂ := ⟨m.1, fun y a => (m.2 y a).imp fun _ h =>
  ⟨h.1, fun u l => (h.2 u l).trans (e (m.1 (h.1.ge.trans (Map.pt_mono _ l)) a))⟩⟩

theorem dim_le (m : IsMap S f) (a : y ∈ S) : (f y).dim ≤ y.dim := by
  obtain ⟨z, g, rfl⟩ := m.exists_graph a
  rw [← m.snd_eq ⟨a, g⟩, g.dim]; exact Map.dim_pt_le ..

theorem isMax (m : IsMap S f) (a : y ∈ S) (c : IsMax y) : IsMax (f y) := by have := m.dim_le a; rw [← Point.dim_eq_zero] at *; omega

theorem le (m : IsMap S f) (a : y ∈ S) (l : y ≤ y') : f y ≤ f y' := by
  obtain ⟨z, rfl, h⟩ := m.2 y a
  obtain ⟨u, l, rfl⟩ := Map.exists_ge _ l
  rw [← h z le_rfl, ← h u ‹_›]; exact Map.pt_mono _ ‹_›

theorem exists_closed (m : IsMap S f) (a : y ∈ S) {x} (l : f y ≤ x) (c : IsMax x) : ∃ y' ≥ y, IsMax y' ∧ f y' = x := by
  obtain ⟨z, rfl, h⟩ := m.2 y a
  obtain ⟨u, l, c, e⟩ := exists_closed_over _ ((h z le_rfl).trans_le l) c
  exact ⟨_, Map.pt_mono _ l, Map.isMax_pt _ c, (h u l).symm.trans e⟩

theorem isClosed_graph (m : IsMap S f) (c : IsClosed S) : IsClosed (Chow.graph S f) := by
  obtain ⟨t, h⟩ := exists_finset_generic c
  choose z g e using fun y : t => m.exists_graph ((h y).2 ⟨y, y.2, le_rfl⟩)
  convert isClosed_iUnion_of_finite fun y => isClosed_Ici (a := z y)
  refine subset_antisymm (fun u a => ?_) (iUnion_subset fun y => m.isUpperSet_graph.Ici_subset ⟨(h _).2 ⟨y, y.2, (e y).ge⟩, g y⟩)
  obtain ⟨y, m, l⟩ := (h _).1 a.1
  exact mem_iUnion.2 ⟨⟨y, m⟩, (g _).le a.2 ((e _).trans_le l)⟩

theorem prod_mem_graph (m : IsMap S f) {x} (c : IsMax y) (d : IsMax x) : y.prod x ∈ Chow.graph S f ↔ y ∈ S ∧ f y = x :=
  ⟨fun g => by simpa using And.intro g.1 (m.snd_eq g).symm, fun ⟨a, e⟩ => ⟨by simpa, fun u l _ => by simp [(Point.isMax_prod.2 ⟨c, d⟩).eq_of_ge l, e]⟩⟩

theorem isClosed (m : IsMap S f) (c : IsClosed S) (d : IsClosed T) : IsClosed (S ∩ f ⁻¹' T) := by
  convert (Y.fst X).isClosedMap _ ((m.isClosed_graph c).inter (d.preimage (Y.snd X).continuous_pt))
  refine subset_antisymm (fun y a => ?_) (image_subset_iff.2 fun z g => ⟨g.1.1, mem_of_eq_of_mem (s := T) (m.snd_eq g.1).symm g.2⟩)
  obtain ⟨z, g, rfl⟩ := m.exists_graph a.1
  exact ⟨z, ⟨⟨a.1, g⟩, mem_of_eq_of_mem (s := T) (m.snd_eq ⟨a.1, g⟩) a.2⟩, rfl⟩

theorem isClosed_image (m : IsMap S f) (c : IsClosed S) : IsClosed (f '' S) := by
  convert (Y.snd X).isClosedMap _ (m.isClosed_graph c) using 1
  refine subset_antisymm (image_subset_iff.2 fun y a => ?_) (image_subset_iff.2 fun z g => ⟨_, g.1, (m.snd_eq g).symm⟩)
  obtain ⟨z, g, rfl⟩ := m.exists_graph a
  exact ⟨z, ⟨a, g⟩, m.snd_eq ⟨a, g⟩⟩

theorem isUpperSet (m : IsMap S f) (u : IsUpperSet T) : IsUpperSet (S ∩ f ⁻¹' T) := fun _ _ l a => ⟨m.1 l a.1, u (m.le a.1 l) a.2⟩

theorem exists_cover (m : IsMap S f) (p : Map W Y) [p.Linear] (a : p.pt w ∈ S) : ∃ (V : Variety k) (_ : V.Projective) (r : Map V W) (_ : r.Linear)
    (q : Map V X) (_ : q.Linear) (v : V.Point), r.pt v = w ∧ w.dim = v.dim ∧ ∀ u ≥ v, q.pt u = f (p.pt (r.pt u)) := by
  have n := m.mono (isUpperSet_Ici _) (m.1.Ici_subset a)
  have key {u} (l : w ≤ u) (c : IsMax u) {x} (d : IsMax x) :
      ((p.comp (W.fst X)).pair (W.snd X)).pt (u.prod x) ∈ Chow.graph (Ici (p.pt w)) f ↔ f (p.pt u) = x := by
    simp [pt_pair _ _ (Point.isMax_prod.2 ⟨c, d⟩), n.prod_mem_graph (p.isMax_pt c) d, p.pt_mono l]
  obtain ⟨z, g, rfl⟩ := exists_onGraph (f := f ∘ p.pt) (y := w) ((n.isClosed_graph isClosed_Ici).preimage ((p.comp (W.fst X)).pair (W.snd X)).continuous_pt)
    (fun u l c => (key l c (n.isMax (p.pt_mono l) (p.isMax_pt c))).2 rfl) fun u l c x d g => ((key l c d).1 g).symm
  refine ⟨_, inferInstance, W.fst X, inferInstance, W.snd X, inferInstance, z, rfl, g.dim, fun u l => ?_⟩
  simpa using n.snd_eq ⟨by simpa using p.pt_mono (Map.pt_mono _ l), onGraph_pair (w := u) (p.comp (W.fst X)) (W.snd X) (by simpa [OnGraph] using g.mono l)⟩

theorem comp (m : IsMap S f) (n : IsMap U h) (t : MapsTo h U S) : IsMap U (f ∘ h) := ⟨n.1, fun w a => by
  obtain ⟨z, rfl, e⟩ := n.2 w a
  obtain ⟨V, _, r, _, q, _, v, rfl, -, H⟩ := m.exists_cover (W.snd Y) (mem_of_eq_of_mem (e z le_rfl) (t a))
  refine ⟨(((W.fst Y).comp r).pair q).pt v, by simp, fun _ l => ?_⟩
  obtain ⟨u, b, rfl⟩ := Map.exists_ge _ l
  simp [H u b, e _ (r.pt_mono b)]⟩

protected theorem pair (m : IsMap S f) (n : IsMap S f') : IsMap S (pair f f') := isMap_extend m.1 fun y a => by
  obtain ⟨z, rfl, e⟩ := m.2 y a
  obtain ⟨V, _, r, _, q, _, v, rfl, -, H⟩ := n.exists_cover (Y.fst X) a
  exact ⟨_, onGraph_pair (w := v) ((Y.fst X).comp r) (((Y.snd X).comp r).pair q) fun u l c => by simp [pt_pair _ _ c, H u l, e _ (r.pt_mono l)], by simp⟩

theorem pair_eq (m : IsMap S f) (n : IsMap S f') (a : y ∈ S) (c : IsMax y) : pair f f' y = (f y).prod (f' y) := by
  have := And.intro m (And.intro n a); exact extend_of_isMax _ c

theorem exists_inverse (m : IsMap S f) (c : IsClosed S) [Nonempty Y.Point] (i : InjOn f {y ∈ S | IsMax y}) (u : IsUpperSet T)
    (s : ∀ x ∈ T, IsMax x → x ∈ f '' S) : ∃ g, IsMap T g ∧ MapsTo g T S ∧ LeftInvOn f g T := by
  have key {x y} (a : IsMax x) (b : IsMax y) : ((X.snd Y).pair (X.fst Y)).pt (x.prod y) ∈ Chow.graph S f ↔ y ∈ S ∧ f y = x := by
    simp [pt_pair _ _ (Point.isMax_prod.2 ⟨a, b⟩), m.prod_mem_graph b a]
  obtain ⟨g, n, h⟩ := exists_isMap u ((m.isClosed_graph c).preimage ((X.snd Y).pair (X.fst Y)).continuous_pt) fun x t d => by
    obtain ⟨y, a, rfl⟩ := s x t d
    obtain ⟨v, l, b⟩ := y.exists_isMax
    have e := d.eq_of_ge (m.le a l)
    exact ⟨v, ⟨b, (key d b).2 ⟨m.1 l a, e⟩⟩, fun w ⟨p, q⟩ => have r := (key d p).1 q; i ⟨r.1, p⟩ ⟨m.1 l a, b⟩ (r.2.trans e.symm)⟩
  have h (x t d) := (key d (n.isMax t d)).1 (h x t d)
  have t : MapsTo g T S := fun x t => mem_of_closed c fun y l d => by obtain ⟨v, l, d, e⟩ := n.exists_closed t l d; exact e ▸ (h v (u l t) d).1
  exact ⟨g, n, t, (m.comp n t).eqOn (isMap_id u) fun x t d => (h x t d).2⟩

end IsMap
end ArthurParameters.Chow
