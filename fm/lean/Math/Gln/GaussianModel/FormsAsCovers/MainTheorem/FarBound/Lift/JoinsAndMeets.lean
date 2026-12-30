import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.ImageSumLength
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.Mass

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift
open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing Real Robustness.Ranks ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  {C : Type*} [Category C] [Abelian C] [Length C] {ι : Type} {X Y Y' Z : D} {V V' W W' W'' : C}

variable (D) in
structure Class where
  σ : Stability D
  complete : σ.Complete σ.mass
  T : D → Prop
  P : D → Prop
  sub {X : D} : P X → T X
  left {X Y Z : D} : IsExt X Y Z → T Y → T Z → T X
  right {X Y Z : D} : IsExt X Y Z → T X → T Y → T Z
  cut (θ : ℝ) {Y : D} : T Y → T (σ.lo θ Y)
  closed {Y : D} : (∀ ε > 0, ∃ X Z, T X ∧ (IsExt X Y Z ∨ IsExt Y X Z) ∧ σ.mass Z ≤ ε) → T Y
  zero : P 0
  sum {X Y : D} : P X → P Y → P (X ⊞ Y)
  gap {X Y Z : D} {θ φ : ℝ} : IsExt X Y Z → P Y → T X → σ.below θ X → σ.above φ Z → θ + 1 / 2 ≤ φ + π → P X ∧ P Z

namespace Class
variable (s : Class D) {t : D → ℝ}

structure Has (Y : D) : Prop where
  band : Band s.σ Y
  mem : s.P Y

structure IsTest (t : D → ℝ) : Prop where
  add ⦃X Y Z : D⦄ : IsExt X Y Z → s.P X → s.P Y → s.P Z → t Y = t X + t Z
  le ⦃X : D⦄ : s.P X → |t X| ≤ s.σ.mass X / 10 ^ 4

def ν (t : D → ℝ) (X : D) : ℝ := s.σ.proj 0 X + t X

structure Quot (Y : D) where
  {N M : D}
  {i : N ⟶ Y}
  {q : Y ⟶ M}
  tri : IsTri i q
  sub : s.Has N
  has : s.Has M

variable {s}

theorem Has.unit (y : s.Has Y) : s.T Y := s.sub y.2
theorem Has.zero : s.Has 0 := ⟨.zero (isZero_zero _), s.zero⟩
theorem Has.sum (x : s.Has X) (y : s.Has Y) : s.Has (X ⊞ Y) := ⟨x.1.biprod y.1, s.sum x.2 y.2⟩

theorem Has.gap (y : s.Has Y) (t : IsExt X Y Z) (x : s.T X) (a : s.σ.below (1 / 5) X) (b : s.σ.above (-(7 / 4)) Z) : s.Has X ∧ s.Has Z :=
  have k := s.gap t y.2 x a b (by linarith [pi_gt_three])
  ⟨⟨⟨t.above₁ y.1.1 b, a⟩, k.1⟩, ⟨b, t.below₃ a y.1.2⟩, k.2⟩

theorem mem_cut (θ) (y : s.P Y) : s.P (s.σ.lo θ Y) ∧ s.P (s.σ.hi θ Y) :=
  s.gap (s.σ.isExt θ Y) y (s.cut θ (s.sub y)) (s.σ.below_lo ..) (s.σ.above_hi ..) (by linarith [pi_gt_three])

theorem IsTest.ν_add (h : s.IsTest t) (e : IsExt X Y Z) (x : s.P X) (y : s.P Y) (z : s.P Z) : s.ν t Y = s.ν t X + s.ν t Z := by
  simp only [ν, h.1 e x y z, s.σ.proj_additive 0 e]; ring

theorem IsTest.ν_quot (h : s.IsTest t) (y : s.Has Y) (Q : s.Quot Y) : s.ν t Y = s.ν t Q.N + s.ν t Q.M := h.ν_add Q.tri.isExt Q.sub.2 y.2 Q.has.2

theorem IsTest.ν_zero (h : s.IsTest t) : s.ν t 0 = 0 := by linarith [h.ν_add (.id_zero 0 (isZero_zero _)) s.zero s.zero s.zero]

theorem IsTest.abs_ν_le (h : s.IsTest t) (y : s.P Y) : |s.ν t Y| ≤ 2 * s.σ.mass Y := by
  have := s.σ.mass_nonneg Y
  have a : |s.σ.proj 0 Y| ≤ ‖s.σ.Z Y‖ := by simpa [Stability.proj] using Complex.abs_re_le_norm _
  grw [ν, abs_add_le, a, s.σ.norm_Z_le, h.2 y]; linarith

theorem IsTest.ν_le (h : s.IsTest t) (y : s.P Y) : s.ν t Y ≤ 2 * s.σ.mass Y := le_of_abs_le (h.abs_ν_le y)

theorem mass_le_proj {σ : Stability D} {θ} (b : σ.Between (θ - 7 / 5) (θ + 7 / 5) X) : σ.mass X ≤ 50 * σ.proj θ X := by
  simpa [σ.mass_lo_eq_zero.2 b.1, σ.mass_hi_eq_zero.2 b.2] using (mass_le_mid σ θ X).2

theorem IsTest.ν_le_hi (h : s.IsTest t) (y : s.Has Y) : s.ν t Y ≤ 2 * s.σ.mass (s.σ.hi (-(17 / 10)) Y) := by
  have := pi_gt_three; have := pi_lt_d2
  obtain ⟨a, b⟩ := s.mem_cut (-(17 / 10)) y.2
  have m := s.σ.mass_mul_cos_le' (θ := -π) (w := 29 / 20) (y.1.1.between_lo (-(17 / 10))).mono (by norm_num) (by linarith)
  have l : 1 / 30 ≤ cos (29 / 20) := (one_sub_mul_le_cos (by norm_num) (by linarith)).trans' (by grw [← pi_gt_three]; norm_num)
  have e W : s.σ.proj (-π) W = -s.σ.proj 0 W := by simp [Stability.proj]
  have := s.σ.mass_nonneg (s.σ.lo (-(17 / 10)) Y)
  grw [← l, e] at m
  grw [h.ν_add (s.σ.isExt ..) a y.2 b, h.ν_le b, ν, (abs_le.1 (h.2 a)).2]
  linarith

theorem IsTest.exists_kernel (h : s.IsTest t) {f : X ⟶ Y} {g : Y ⟶ Z} (k : IsTri f g) (low : s.σ.below (7 / 5) X) (y : s.Has Y) (z : s.Has Z) :
    ∃ (N W : _) (i : N ⟶ X) (q : X ⟶ W), IsTri i q ∧ s.Has N ∧ s.σ.above (1 / 5) W ∧ s.ν t Z + s.ν t N ≤ s.ν t Y := by
  have := pi_gt_d2
  have x := s.left k.isExt y.unit z.unit
  have top := low.between_hi (4 / 5); have lo := s.σ.below_lo (4 / 5) X; have mid := lo.between_hi (1 / 5)
  obtain ⟨J, a, b⟩ := (s.σ.isExt (4 / 5) X).assoc k.isExt
  have j := b.above₂ top.1.mono z.1.1
  obtain ⟨p₁, p₂⟩ := s.gap a y.2 (s.cut _ x) lo j (by linarith)
  have p₃ := (s.gap b.rot z.2 (s.sub p₂) (a.below₃ lo y.1.2) (top.1.shift 1 (θ := 4 / 5 - π)) (by linarith)).2
  obtain ⟨p₄, p₅⟩ := s.mem_cut (1 / 5) p₁
  obtain ⟨W, ⟨i, q, c⟩, d⟩ := (s.σ.isExt (1 / 5) _).assoc (s.σ.isExt (4 / 5) X)
  refine ⟨_, W, i, q, c, ⟨⟨(a.above₁ y.1.1 j).lo _, s.σ.below_lo ..⟩, p₄⟩, d.above₂ mid.1 top.1.mono, ?_⟩
  have e₁ := h.ν_add a p₁ y.2 p₂; have e₂ := h.ν_add (s.σ.isExt ..) p₄ p₁ p₅; have e₃ := (abs_le.1 (h.2 p₃)).2
  rw [Stability.mass_shift] at e₃; unfold ν at *
  linarith [h.1 b.rot p₂ z.2 p₃, s.σ.proj_additive 0 b, (abs_le.1 (h.2 p₅)).1, mass_le_proj (θ := 0) top.mono, mass_le_proj (θ := 0) mid.mono,
    s.σ.mass_nonneg (s.σ.hi (4 / 5) X), s.σ.mass_nonneg (s.σ.hi (1 / 5) (s.σ.lo (4 / 5) X))]

def Spans (s : Class D) (A : D ⥤ C) (v : V ⟶ A.obj Y) : Prop := ∀ ⦃X⦄, s.T X → s.σ.above (-(7 / 4)) X → ∀ p : Y ⟶ X, v ≫ A.map p = 0 → p = 0

variable {A : D ⥤ C} {v : V ⟶ A.obj Y} {i : X ⟶ Y} {q : Y ⟶ Z}

theorem Spans.epi (h : s.Spans A v) (e : V' ⟶ V) [Epi e] : s.Spans A (e ≫ v) := fun _ x a p z => h x a p (zero_of_epi_comp e (by simpa using z))

theorem Spans.of_comp {e : V' ⟶ V} (h : s.Spans A (e ≫ v)) : s.Spans A v := fun _ x a p z => h x a p (by simp [z])

theorem Spans.quot (h : s.Spans A v) (t : IsTri i q) (b : s.σ.below (1 / 5) X) : s.Spans A (v ≫ A.map q) := fun _ x a p e =>
  have := pi_gt_three
  t.cancel_right ((b.shift 1 (θ := -2)).perp a) ((h x a _ (by simpa using e)).trans comp_zero.symm)

theorem Spans.below (h : s.Spans A v) (t : IsTri i q) (b : s.σ.below (1 / 5) X) (z : s.T Z) (e : v ≫ A.map q = 0) : s.σ.below (-(7 / 4)) Z :=
  s.σ.below_iff.2 fun _ x p => by
    obtain ⟨u, rfl⟩ := (s.σ.isTri (-(7 / 4)) Z).desc p ((s.σ.below_lo ..).perp x le_rfl _)
    rw [h.quot t b (s.right (s.σ.isExt ..) (s.cut _ z) z) (s.σ.above_hi ..) (s.σ.hiπ _ _) (by rw [e, zero_comp]), zero_comp]

end Class

variable (ι D C) in
structure Scene extends Class D where
  (A B : D ⥤ C)
  [addA : A.Additive]
  [addB : B.Additive]
  act (Y : D) : ι → (A.obj Y ⟶ B.obj Y)
  first : IsRow σ A
  second : IsRow σ B
  natural {Y Z : D} : T Y → T Z → ∀ (f : Y ⟶ Z) i, A.map f ≫ act Z i = act Y i ≫ B.map f
  span {Y : D} {V : C} (v : V ⟶ A.obj Y) : toClass.Has Y → ∃ S : Sub σ A v, T S.A ∧ toClass.Spans A S.w

namespace Scene
attribute [instance] addA addB
variable (s : Scene D C ι) {t : D → ℝ}

def width (a : ι → (V ⟶ W)) (v : V ⟶ s.A.obj Y) : ℝ := reach fun i => biprod.lift (a i) (v ≫ s.act Y i)

variable {s}

theorem width_le (u : V' ⟶ V) (a : ι → (V ⟶ W)) (v : V ⟶ s.A.obj Y) : s.width (u ≫ a ·) (u ≫ v) ≤ s.width a v :=
  (congrArg reach (funext fun _ => by ext <;> simp)).trans_le (reach_precomp u _)

theorem width_epi (u : V' ⟶ V) [Epi u] (a : ι → (V ⟶ W)) (v : V ⟶ s.A.obj Y) : s.width (u ≫ a ·) (u ≫ v) = s.width a v :=
  (width_le ..).antisymm <| Among.le fun _ _ z i => zero_of_epi_comp u (by simpa [biprod.lift_eq] using z i)

theorem left_le_width (a : ι → (V ⟶ W)) (v : V ⟶ s.A.obj Y) : reach a ≤ s.width a v := by
  simpa using! reach_comp_le (fun i => biprod.lift (a i) (v ≫ s.act _ i)) biprod.fst

theorem graph_map (y : s.T Y) (z : s.T Z) (a : V ⟶ W) (v : V ⟶ s.A.obj Y) (p : W ⟶ W') (f : Y ⟶ Z) (i) :
    biprod.lift a (v ≫ s.act Y i) ≫ biprod.map p (s.B.map f) = biprod.lift (a ≫ p) ((v ≫ s.A.map f) ≫ s.act Z i) := by ext <;> simp [s.natural y z]

theorem exists_span (v : V ⟶ s.A.obj Y) (y : s.Has Y) : ∃ (Q : s.Quot Y) (w : _), w ≫ s.A.map Q.i = v ∧ s.Spans s.A w :=
  let ⟨S, u, h⟩ := s.span v y
  have k := y.gap S.tri.isExt u S.below S.above
  ⟨⟨S.tri, k.1, k.2⟩, S.w, S.fac, h⟩

theorem exists_join (h : s.IsTest t) (γ : V ⟶ V') (v : V' ⟶ s.A.obj Y) {v' : V ⟶ s.A.obj Y'} (y : s.Has Y) (y' : s.Has Y') (spans : s.Spans s.A v') :
    ∃ (J : _) (w : V ⟶ s.A.obj J) (Q : s.Quot Y), s.Has J ∧ s.Spans s.A w ∧ s.ν t Y' + s.ν t Q.N ≤ s.ν t J ∧
      (∀ {T} (k : T ⟶ V), k ≫ v' = 0 → k ≫ γ ≫ v ≫ s.A.map Q.q = 0) ∧
      ∀ {E W W' W'' x} (a : ι → (V ⟶ E)) (b : ι → (V' ⟶ W)) (p : E ⟶ W) (p' : E ⟶ W') (q : W ⟶ W''), (∀ i, a i ≫ p = γ ≫ b i) →
        (∀ {T} (k : T ⟶ E), k ≫ p' = 0 → k ≫ p ≫ q = 0) → (∀ {T} (k : T ⟶ E), k ≫ p' = 0 → k ≫ p = 0 → rank k ≤ x) →
          s.width a w + s.width (b · ≫ q) (v ≫ s.A.map Q.q) ≤ s.width b v + s.width (a · ≫ p') v' + x := by
  have := pi_gt_d2; have := pi_lt_d2
  obtain ⟨S, w, e, sw⟩ := exists_span (γ ≫ v ≫ s.A.map biprod.inl + v' ≫ s.A.map biprod.inr) (y.sum y')
  obtain ⟨j, j', ej⟩ : ∃ j j', biprod.lift j j' = S.i := ⟨S.i ≫ biprod.fst, S.i ≫ biprod.snd, by ext <;> simp⟩
  have e₁ : w ≫ s.A.map j = γ ≫ v := by simpa [← Functor.map_comp, ← ej] using e =≫ s.A.map biprod.fst
  have e₂ : w ≫ s.A.map j' = v' := by simpa [← Functor.map_comp, ← ej] using e =≫ s.A.map biprod.snd
  obtain ⟨F, f, a⟩ := IsTri.cocone j'
  obtain ⟨d, r⟩ := a.rot
  have low := spans.below r S.sub.1.2 (s.right r.isExt S.sub.unit y'.unit) (by simp [← e₂, ← Functor.map_comp, r.zero])
  obtain ⟨N, U, i, u, b, n, high, le⟩ := h.exists_kernel a low.of_shift S.sub y'
  obtain ⟨M, q, c⟩ := IsTri.cone (i ≫ f ≫ j)
  have m : s.Has M := And.right <| y.gap c.isExt n.unit n.1.2 <| by
    obtain ⟨_, _, k⟩ := IsTri.cone (i ≫ f)
    obtain ⟨_, g, l⟩ := IsTri.cone ((i ≫ f) ≫ S.i)
    obtain ⟨_, _, o₁, -⟩ := b.exists_octahedron a k
    obtain ⟨_, _, o₂, -⟩ := k.exists_octahedron S.tri l
    obtain ⟨_, _, o₃, -⟩ := c.exists_octahedron (.biprod Y Y') (s := g) (by convert l using 1; ext <;> simp [← ej, a.zero])
    exact o₃.isExt.above₁ (o₂.isExt.above₂ (o₁.isExt.above₂ high.mono y'.1.1) S.has.1.1) y'.1.1
  have kill {H : D ⥤ C} [H.Additive] (row : IsRow s.σ H) {T} (k : T ⟶ H.obj S.N) (z : k ≫ H.map j' = 0) : k ≫ H.map j ≫ H.map q = 0 := by
    obtain ⟨k, rfl⟩ := row.lift a y'.1.1.mono z
    obtain ⟨k, rfl⟩ := row.lift (v := k) b high.mono ((isZero_of_len (row.zero high)).eq_of_tgt ..)
    simp [← Functor.map_comp, show i ≫ f ≫ j ≫ q = 0 by simpa using c.zero]
  refine ⟨_, w, ⟨c, n, m⟩, S.sub, sw, le, fun k z => by simpa [reassoc_of% e₁] using kill s.first (k ≫ w) (by simpa [e₂]), fun {E _ _ _ x} α β p p' g comm z small => ?_⟩
  have key := reach_modular (x := x) (fun i => biprod.lift (α i) (w ≫ s.act _ i)) (biprod.map p (s.B.map j)) (biprod.map p' (s.B.map j')) (biprod.map g (s.B.map q))
    (fun k o => by
      ext
      · simpa using z (k ≫ biprod.fst) (by simpa using o =≫ biprod.fst)
      · simpa using kill s.second (k ≫ biprod.snd) (by simpa using o =≫ biprod.snd))
    fun k o' o => by
      have := s.second.mono S.tri S.has.1.1.mono
      have a : k ≫ biprod.snd ≫ s.B.map j = 0 := by simpa using o =≫ biprod.snd
      have b : k ≫ biprod.snd ≫ s.B.map j' = 0 := by simpa using o' =≫ biprod.snd
      have z : k ≫ biprod.snd = 0 := zero_of_comp_mono (s.B.map S.i) (by simp [← ej, biprod.lift_eq, reassoc_of% a, reassoc_of% b])
      rw [show k = (k ≫ biprod.fst) ≫ biprod.inl by ext <;> simp [z], rank_comp_mono]
      exact small _ (by simpa using o' =≫ biprod.fst) (by simpa using o =≫ biprod.fst)
  have sub := Among.add_le (f := fun i => biprod.lift (β i) (v ≫ s.act _ i)) (f' := fun i => biprod.lift (α i) (w ≫ s.act _ i) ≫ biprod.map p (s.B.map j))
    (fun _ _ z i => by simp only [graph_map S.sub.unit y.unit, e₁, comm]; simpa [biprod.lift_eq] using γ ≫= z i) (biprod.map g (s.B.map q))
  simp only [← Category.assoc _ (biprod.map p _), graph_map S.sub.unit y.unit, graph_map S.sub.unit y'.unit, graph_map y.unit m.unit, e₂] at key sub
  unfold width; linarith

end Scene
end FormsAsCovers.Summit.Far.Lift
