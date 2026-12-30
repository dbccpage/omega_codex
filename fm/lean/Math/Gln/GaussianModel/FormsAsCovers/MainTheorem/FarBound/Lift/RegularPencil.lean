import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.PencilLength

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift
open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing Real Robustness.Ranks
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  {C : Type*} [Category C] [Abelian C] [Length C] {ι : Type} {t : D → ℝ} {F Y Z : D} {V W : C} {e : ℝ}

theorem Class.IsTest.test_cone {s : Class D} (h : s.IsTest t) (f : Y ⟶ Z) (y : s.Has Y) (z : s.Has Z) : |t Z - t Y| ≤ s.σ.mass (cone f) / 10 ^ 4 := by
  have := pi_gt_d2
  have c := s.right (ext_cone f) y.unit z.unit; have low := s.σ.below_lo (-(7 / 4)) (cone f); have l := s.cut (-(7 / 4)) c
  obtain ⟨I, a, b⟩ := (ext_cone f).assoc' (s.σ.isExt (-(7 / 4)) _)
  obtain ⟨i, q⟩ := z.gap b (s.left b z.unit (s.right (s.σ.isExt ..) l c)) (a.below₂ y.1.2 low.mono) (s.σ.above_hi ..)
  have m := s.σ.mass_cuts (s.σ.cuts (-(7 / 4)) (cone f))
  generalize s.σ.lo (-(7 / 4)) (cone f) = L at *
  obtain ⟨J, u, v⟩ := a.assoc' (s.σ.isExt (4 / 5 - π) _)
  have bot := s.σ.below_lo (4 / 5 - π) L; have top := s.σ.above_hi (4 / 5 - π) L
  obtain ⟨j, p⟩ := s.gap v i.2 (s.left v i.unit (s.right (s.σ.isExt ..) (s.cut _ l) l)) (u.below₂ y.1.2 bot.mono) top (by linarith)
  have k := (s.gap u.inv y.2 (s.left u.inv y.unit (s.sub j)) (bot.shift (-1) (θ := 4 / 5)) (v.above₁ i.1.1 top) (by linarith)).1
  have e₁ := abs_le.1 (h.2 k); have e₂ := abs_le.1 (h.2 p); have e₃ := abs_le.1 (h.2 q.2)
  rw [Stability.mass_shift] at e₁
  rw [h.1 b i.2 z.2 q.2, h.1 v j i.2 p, h.1 u.inv k y.2 j, abs_le]
  constructor <;> linarith [s.σ.mass_cuts (s.σ.cuts (4 / 5 - π) L), e₁.1, e₁.2, e₂.1, e₂.2, e₃.1, e₃.2]

namespace Scene
variable {s : Scene D C ι}

theorem exists_graph (u : V ⟶ s.A.obj Y) (v : V ⟶ s.A.obj Z) (y : s.Has Y) (z : s.Has Z) : ∃ (Q : s.Quot (Y ⊞ Z)) (w : _), s.Spans s.A w ∧
    w ≫ s.A.map (Q.i ≫ biprod.fst) = u ∧ w ≫ s.A.map (Q.i ≫ biprod.snd) = v ∧ reach (w ≫ s.act _ ·) = s.width (u ≫ s.act Y ·) v := by
  obtain ⟨Q, w, e, k⟩ := exists_span (u ≫ s.A.map biprod.inl + v ≫ s.A.map biprod.inr) (y.sum z)
  have a : w ≫ s.A.map (Q.i ≫ biprod.fst) = u := by simpa [← Functor.map_comp] using e =≫ s.A.map biprod.fst
  have b : w ≫ s.A.map (Q.i ≫ biprod.snd) = v := by simpa [← Functor.map_comp] using e =≫ s.A.map biprod.snd
  have := s.second.mono Q.tri Q.has.1.1.mono; have := preservesBinaryBiproducts_of_preservesBiproducts s.B
  refine ⟨Q, w, k, a, b, (reach_comp_mono _ (s.B.map Q.i ≫ (s.B.mapBiprod Y Z).hom)).symm.trans (congrArg reach (funext fun i => ?_))⟩
  simp only [← a, ← b, Category.assoc, s.natural Q.sub.unit y.unit, s.natural Q.sub.unit z.unit]
  ext <;> simp [Functor.mapBiprod_hom]

theorem width_comp_le {W'} (a : ι → (V ⟶ W)) (p : W ⟶ W') (v : V ⟶ s.A.obj Y) : s.width (a · ≫ p) v ≤ s.width a v :=
  (congrArg reach (funext fun _ => by ext <;> simp)).trans_le (reach_comp_le _ (biprod.map p (𝟙 _)))

end Scene

namespace Rule
variable (s : Rule D C ι) {X : Rep C ι}

structure Regular (F : D) (e : ℝ) : Prop where
  narrow : s.σ.Between (-(1 / 5)) (1 / 5) F
  mem : s.P F
  key {Y : D} {V : C} {w : V ⟶ s.A.obj Y} (p : Y ⟶ F) : s.Has Y → s.Spans s.A w → ∃ (O : D) (j : O ⟶ Y), s.σ.below (-(7 / 4)) (cone j) ∧
    10 ^ 9 * s.σ.mass (cone (j ≫ p)) ≤ s.K * (reach (w ≫ s.act Y ·) - len (s.B.obj F)) + s.K ^ 2 * (len (s.A.obj F) - rank (w ≫ s.A.map p) + e)
  quot (Q : s.Quot F) : 2 * s.σ.mass Q.M ≤ s.K * (rank (s.A.map Q.q) + e)

structure Near (φ : X ⟶ parallelFamily (s.act F)) (e : ℝ) : Prop extends s.Regular F e where
  fst : len (s.A.obj F) ≤ rank (φ.app .zero) + e
  snd : isoError (φ.app .one) ≤ e

variable {s}

theorem Regular.has (r : s.Regular F e) : s.Has F := ⟨r.narrow.mono, r.mem⟩

theorem Regular.ν_le (r : s.Regular F e) (h : s.IsTest t) (u : V ⟶ s.A.obj F) {v : V ⟶ s.A.obj Y} (y : s.Has Y) (k : s.Spans s.A v) :
    s.ν t Y ≤ s.ν t F + s.K * (s.width (u ≫ s.act F ·) v - len (s.B.obj F)) + s.K ^ 2 * (len (s.A.obj F) - rank u + e) := by
  obtain ⟨Q, w, sw, rfl, rfl, width⟩ := Scene.exists_graph u v r.has y
  obtain ⟨O, j, low, near⟩ := r.key (Q.i ≫ biprod.fst) Q.sub sw
  have m := mass_cones_le s.σ r.narrow y.1 Q.tri.isExt Q.has.1.1 j (Q.i ≫ biprod.fst) (Q.i ≫ biprod.snd) low <| (ext_comp rfl).below₂ low <|
    k.below (tri_cone _) Q.sub.1.2 (s.right (ext_cone _) Q.sub.unit y.unit) (by rw [Category.assoc, ← Functor.map_comp, (tri_cone _).zero]; simp)
  rw [width] at near; unfold Class.ν
  linarith [neg_le_of_abs_le (h.test_cone (Q.i ≫ biprod.fst) Q.sub r.has), le_of_abs_le (h.test_cone (Q.i ≫ biprod.snd) Q.sub y),
    s.σ.mass_nonneg (cone (Q.i ≫ biprod.fst)), s.σ.mass_nonneg (cone (Q.i ≫ biprod.snd)), s.σ.mass_nonneg (cone (j ≫ Q.i ≫ biprod.fst))]

theorem Regular.ν_quot_le (r : s.Regular F e) (h : s.IsTest t) (p : Y ⟶ F) {v : V ⟶ s.A.obj Y} (y : s.Has Y) (k : s.Spans s.A v) (Q : s.Quot Y) :
    s.ν t Q.M ≤ s.ν t F + s.K * (reach (v ≫ s.act Y ·) - len (s.B.obj F)) + s.K ^ 2 * (len (s.A.obj F) - rank (v ≫ s.A.map p) + e) := by
  have := s.pos
  refine (r.ν_le h (v ≫ s.A.map p) Q.has (k.quot Q.tri Q.sub.1.2)).trans ?_
  gcongr
  exact (congrArg reach (funext fun _ => by ext <;> simp [s.natural y.unit r.has.unit, s.natural y.unit Q.has.unit])).trans_le
    (reach_comp_le _ (biprod.lift (s.B.map p) (s.B.map Q.q)))

theorem Regular.le_reach (r : s.Regular F e) (pos : 0 < s.K) (p : Y ⟶ F) {v : V ⟶ s.A.obj Y} (y : s.Has Y) (k : s.Spans s.A v) :
    len (s.B.obj F) ≤ reach (v ≫ s.act Y ·) + s.K * (len (s.A.obj F) - rank (v ≫ s.A.map p) + e) :=
  let ⟨_, j, _, l⟩ := r.key p y k
  le_of_mul_le_mul_left (by linarith [s.σ.mass_nonneg (cone (j ≫ p))]) pos

theorem Regular.quot_le (r : s.Regular F e) (h : s.IsTest t) (Q : s.Quot F) {v : V ⟶ s.A.obj F} (z : v ≫ s.A.map Q.q = 0) :
    s.ν t Q.M ≤ s.K * (len (s.A.obj F) - rank v + e) := by
  have := s.pos
  grw [h.ν_le Q.has.2, r.quot, le_sub_iff_add_le'.2 (rank_add_rank_le z)]

variable {φ : X ⟶ parallelFamily (s.act F)} (n : s.Near φ e) (h : s.IsTest t)
include n h

theorem Near.size_le : s.size t X ≤ s.ν t F + (s.K + 2 * s.K ^ 2) * e := Rule.size_le fun p => by
  have := s.pos
  have w := Scene.width_comp_le (arrow X) (φ.app _) p.v
  simp only [arrow_comm] at w
  grw [Probe.value, n.ν_le h (φ.app .zero) p.has p.spans, show s.width (φ.app .zero ≫ s.act F ·) p.v ≤ _ from w, n.fst,
    show len (tgt X) ≤ e + len (s.B.obj F) from sub_le_iff_le_add.1 (le_of_abs_le ((abs_len_sub_le _).trans n.snd))]
  linarith

theorem Near.le_size : s.ν t F ≤ s.size t X + 2 * s.K * e := by
  have := s.pos
  obtain ⟨Q, w, fac, k⟩ := Scene.exists_span (s := s.toScene) (φ.app .zero) n.has
  have q := n.quot_le h Q (v := φ.app .zero) (by simp [← fac, ← Functor.map_comp, Q.tri.zero])
  have := s.second.mono Q.tri Q.has.1.1.mono
  have l : s.width (arrow X) w ≤ len (tgt X) := (reach_comp_mono _ (biprod.map (𝟙 _) (s.B.map Q.i))).ge.trans <|
    (reach_le (biprod.lift (𝟙 _) (φ.app .one)) fun i => ⟨arrow X i, by simp only [Scene.graph_map Q.sub.unit n.has.unit, fac]; ext <;> simp⟩).trans (rank_le_src _)
  grw [← Rule.le_size h ⟨w, Q.sub, k⟩, Probe.value, l, h.ν_quot n.has Q, q, n.fst]
  linarith

end Rule
end FormsAsCovers.Summit.Far.Lift
