import Gln.GaussianModel.FormsAsCovers.Cover.Defs

noncomputable section

namespace FormsAsCovers.Cover.Hartogs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter FormsAsCovers.Powers.Bands

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : GaussianFoundations.Flow} {c : GaussianFoundations.Curve L Z} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

variable (c) in
def Normal (A A' : c.Point → L.Sub ι) : Prop := ∃ (κ : Type) (_ : Finite κ) (X Y : L.Sub κ) (m : Mat κ ι), c.Alg X ∧ c.Alg Y ∧
  ∀ᶠ y : c.Point in c.generic, A y = (X ⊓ y Y).map m ∧ A' y = (y X ⊓ Y).map m

namespace Normal
variable {A A' B B' : c.Point → L.Sub ι}

protected theorem map (g : Mat ι κ) : Normal c A A' → Normal c (fun y => (A y).map g) fun y => (A' y).map g
  | ⟨_, _, X, Y, m, x, y, e⟩ => ⟨_, _, X, Y, g.comp m, x, y, e.mono fun _ e => by simp only [e, Lin.Sub.map_map, and_self]⟩

protected theorem comap (g : Mat κ ι) : Normal c A A' → Normal c (fun y => (A y).comap g) fun y => (A' y).comap g := by
  rintro ⟨_, _, X, Y, m, x, y, e⟩
  refine ⟨_, inferInstance, X.comap .fst ⊓ ker (m.comp .fst - g.comp .snd), Y.comap .fst, .snd, by in_class, by in_class, ?_⟩
  filter_upwards [e, c.eventually_dom x, c.eventually_dom y] with p e a b
  simp only [e, comap_map_inf]
  simp (disch := in_class)

protected theorem inf : Normal c A A' → Normal c B B' → Normal c (fun y => A y ⊓ B y) fun y => A' y ⊓ B' y := by
  rintro ⟨_, _, X, Y, m, x, y, e⟩ ⟨_, _, X', Y', m', x', y', e'⟩
  refine ⟨_, inferInstance, X.comap .fst ⊓ X'.comap .snd ⊓ ker (m.comp .fst - m'.comp .snd), Y.comap .fst ⊓ Y'.comap .snd, m.comp .fst, by in_class, by in_class, ?_⟩
  filter_upwards [e, e', c.eventually_dom x, c.eventually_dom y, c.eventually_dom x', c.eventually_dom y'] with p e e' _ _ _ _
  simp only [e, e', map_inf_map]
  simp (disch := in_class)

end Normal

theorem exists_rk_inf {X Y : L.Sub ι} (x : c.Alg X) (y : c.Alg Y) : ∃ r, ∀ᶠ p : c.Point in c.generic, rk (X ⊓ p Y) = r ∧ rk (p X ⊓ Y) = r := by
  refine ⟨rk X + rk Y - joint c X Y, ?_⟩
  filter_upwards [eventually_joint x y, eventually_joint y x, c.eventually_dom x, c.eventually_dom y] with p a b d d'
  have e : rk (p X) = _ := p.emb.rk_eq d
  have e' : rk (p Y) = _ := p.emb.rk_eq d'
  rw [joint_comm x y, sup_comm] at b
  constructor <;> linarith [a.1, b.1, rk_sup_add_inf X (p Y), rk_sup_add_inf (p X) Y]

theorem rk_inf_le_value {X : L.Sub ι} (x : c.Alg X) : ∀ᶠ p : c.Point in c.generic, ∀ C, c.C C → rk (X ⊓ C) ≤ rk (p X ⊓ C) := by
  filter_upwards [Curve.fine, c.eventually_dom x] with p fine d C k
  suffices Dense {s | rk (X ⊓ C) ≤ rk (p (c.tr s X) ⊓ C)} by
    have cont := p.continuous_tr d
    simpa using (isClosed_le continuous_const (by fun_prop)).closure_subset (this 1)
  refine dense_iff_inter_open.2 fun U o ne => ?_
  obtain ⟨v, pos, m⟩ : ∃ v, 0 < p.unit v ∧ p.offset v ∈ U := by
    have := (fine.preserving.measure_preimage o.nullMeasurableSet).trans_ne (o.measure_ne_zero _ ne)
    rw [Ne, MeasureTheory.withDensity_apply_eq_zero p.measurable_unit.ennreal_ofReal] at this
    exact (MeasureTheory.nonempty_of_measure_ne_zero this).imp fun _ => by simp
  have := (Places.val v).excess_spec_le X C
  rw [(Curve.Point.pure_of_unit pos).val_eq d, exc, ← Places.val_sup v (p.neutral _) (c.C.neutral k), Spec.rk_eq, Spec.rk_eq, exc] at this
  have r : rk (p (c.tr (p.offset v) X)) = _ := (p.emb.rk_eq (p.dom_tr _ d)).trans (c.rk_tr ..)
  exact ⟨_, m, by rw [Set.mem_ofPred]; linarith [rk_sup_add_inf X C, rk_sup_add_inf (p (c.tr (p.offset v) X)) C]⟩

section
open Formula (left first second eval)
variable (f : Formula c ι)

abbrev _root_.FormsAsCovers.Cover.Formula.const (X : L.Sub ι) (h : c.C X) : Formula c ι := left X (c.alg_of_const h) (c.finiteHeight_of_const h)

theorem _root_.FormsAsCovers.Cover.Formula.normal : Normal c f.first f.second := by
  induction f with
  | left X a => exact ⟨_, _, X, ⊤, 1, a, Class.top _, .of_forall fun y => by simp [first, second]⟩
  | right X a => exact ⟨_, _, ⊤, X, 1, Class.top _, a, .of_forall fun y => by simp [first, second]⟩
  | inf _ _ h k => exact h.inf k
  | sup _ _ h k => unfold first second; simp only [eval, Lin.Sub.sup_eq_map]; exact ((h.comap _).inf (k.comap _)).map _
  | map m _ h => exact h.map m
  | comap m _ h => exact h.comap m
  | perm g _ h =>
    obtain ⟨_, _, X, Y, m, x, y, e⟩ := h
    exact ⟨_, _, GaussianFoundations.perm g X, GaussianFoundations.perm g Y, m, by simpa, by simpa, e.mono fun y e => by
      simp only [first, second] at e; simp [first, second, e, y.map_perm]⟩
  | relComp _ _ h k => unfold first second; simp only [eval, Lin.Sub.relComp]; exact .map _ (.inf (.comap _ k) (.comap _ (h.comap _)))

theorem _root_.FormsAsCovers.Cover.Formula.mem (y : c.Point) : (c.Alg ⊓ Bdl) (f.first y) ∧ (c.Alg ⊓ Bdl) (f.second y) := by
  induction f with
  | left X a b => exact ⟨⟨a, b⟩, c.alg_of_const (y.const X), y.isBundle_point_apply X⟩
  | right X a b => exact ⟨⟨c.alg_of_const (y.const X), y.isBundle_point_apply X⟩, a, b⟩
  | inf _ _ h k => exact ⟨Class.inf _ h.1 k.1, Class.inf _ h.2 k.2⟩
  | sup _ _ h k => exact ⟨Class.sup _ h.1 k.1, Class.sup _ h.2 k.2⟩
  | map m _ h => exact ⟨Class.map _ h.1, Class.map _ h.2⟩
  | comap m _ h => exact ⟨Class.comap _ h.1, Class.comap _ h.2⟩
  | perm g _ h => exact ⟨⟨c.alg_perm.2 h.1.1, (subbundle_perm_iff g).2 h.1.2⟩, c.alg_perm.2 h.2.1, (subbundle_perm_iff g).2 h.2.2⟩
  | relComp _ _ h k => exact ⟨Class.relComp _ h.1 k.1, Class.relComp _ h.2 k.2⟩

theorem _root_.FormsAsCovers.Cover.Formula.exists_rk : ∃ r, ∀ᶠ y in c.generic, rk (f.first y) = r ∧ rk (f.second y) = r := by
  obtain ⟨_, _, X, Y, m, x, y, e⟩ := f.normal
  obtain ⟨⟨r, a⟩, s, b⟩ := And.intro (exists_rk_inf x y) (exists_rk_inf (X := X ⊓ ker m) (by in_class) y)
  refine ⟨r - s, ?_⟩
  filter_upwards [e, a, b, c.eventually_dom x] with p e a b d
  rw [show p (X ⊓ ker m) = p X ⊓ ker m by simp (disch := in_class), inf_right_comm, inf_right_comm (p X)] at b
  rw [e.1, e.2]
  constructor <;> linarith [a.1, a.2, b.1, b.2, rk_exact m (X ⊓ p Y), rk_exact m (p X ⊓ Y)]

theorem _root_.FormsAsCovers.Cover.Formula.exists_excess_slices_eq (g : Formula c ι) : ∃ r, ∀ᶠ y in c.generic, exc (f.first y) (g.first y) = r ∧ exc (f.second y) (g.second y) = r := by
  obtain ⟨⟨r, a⟩, s, b⟩ := And.intro (f.sup g).exists_rk g.exists_rk
  exact ⟨r - s, (a.and b).mono fun y h => ⟨congr($(h.1.1) - $(h.2.1)), congr($(h.1.2) - $(h.2.2))⟩⟩

theorem _root_.FormsAsCovers.Cover.Formula.excess_value_le : ∀ᶠ x in c.generic, ∀ᶠ y : c.Point in c.generic, ∀ G, c.C G → exc G (y (f.second x)) ≤ exc G (f.first y) := by
  obtain ⟨_, _, X, Y, m, a, b, e⟩ := f.normal
  obtain ⟨s, k⟩ := exists_rk_inf (X := X ⊓ ker m) (by in_class) b
  have eq (G W) : exc G (Lin.Sub.map (L := L) m W) = rk G - rk (W ⊓ G.comap m) + rk (W ⊓ ker m) := by
    rw [exc, sup_comm]; linarith [rk_fibre m W G, rk_exact m W]
  filter_upwards [e, k, c.eventually_dom a, rk_inf_le_value a] with x ex kx dx le
  filter_upwards [e, k, c.eventually_dom b, c.eventually_dom (c.alg_of_const (x.const X))] with y ey ky dy dX G g
  have fix := y.map_const (x.const X)
  have r : rk (y (x X ⊓ Y ⊓ ker m)) = _ := y.emb.rk_eq (by in_class)
  rw [show y (x X ⊓ Y ⊓ ker m) = y (x X) ⊓ y Y ⊓ ker m by simp (disch := in_class), fix] at r
  rw [show x (X ⊓ ker m) = x X ⊓ ker m by simp (disch := in_class), inf_right_comm (x X)] at kx
  rw [inf_right_comm] at ky
  rw [ex.2, ey.1, show y ((x X ⊓ Y).map m) = (y (x X) ⊓ y Y).map m by simp (disch := in_class), fix, eq, eq, r, kx.2, ky.1, inf_assoc, inf_assoc]
  linarith [le (y Y ⊓ G.comap m) (Class.inf _ (y.const Y) (Class.comap _ g))]

end

end FormsAsCovers.Cover.Hartogs
