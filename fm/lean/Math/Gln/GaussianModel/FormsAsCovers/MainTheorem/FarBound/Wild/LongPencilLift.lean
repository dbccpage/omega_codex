import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.PencilLength

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Lift.Rule

open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing Real Robustness.Ranks ZeroObject
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  {C : Type*} [Category C] [Abelian C] [Length C] {ι : Type} (s : Rule D C ι)

structure Scalar where
  app (Y : D) : Y ⟶ Y
  natural {Y Z} : s.T Y → s.T Z → ∀ f : Y ⟶ Z, f ≫ app Z = app Y ≫ f
  mul : ι → ι
  act {Y} : s.T Y → ∀ i, s.A.map (app Y) ≫ s.act Y i = s.act Y (mul i)

variable {s} {X : Rep C ι} {t t₀ : D → ℝ} {V W W' : C} {Y : D} {c : ℝ}

theorem mass_le_width (a : ι → (V ⟶ W)) {v : V ⟶ s.A.obj Y} (y : s.Has Y) (k : s.Spans s.A v) : 2 * s.σ.mass (s.σ.hi (-(17 / 10)) Y) ≤ s.K * s.width a v :=
  (s.bounded y k).trans (mul_le_mul_of_nonneg_left (by simpa using! reach_comp_le (fun i => biprod.lift (a i) (v ≫ s.act _ i)) biprod.snd) s.pos)

theorem mass_le_wide {σ : Stability D} {θ w : ℝ} (b : σ.Between (θ - w) (θ + w) Y) (p : 0 ≤ w := by norm_num) (l : w ≤ 1.57 := by norm_num) :
    σ.mass Y * (1 - 2 / 3.14 * w) ≤ σ.proj θ Y := by
  have := pi_gt_d2; have := σ.mass_nonneg Y
  grw [← σ.mass_mul_cos_le' b p (by linarith), ← one_sub_mul_le_cos p (by linarith), ← pi_gt_d2]

theorem ν_le_low (h : s.IsTest t) (y : s.P Y) (b : s.σ.Between (-(7 / 4)) (-(8 / 5)) Y) : 100 * s.ν t Y + s.σ.mass Y ≤ 0 := by
  have := pi_lt_d2; have := pi_gt_d2
  have e : s.σ.proj (-π) Y = -s.σ.proj 0 Y := by simp [Stability.proj]
  unfold Class.ν
  linarith [mass_le_wide (θ := -π) (w := 1.55) b.mono, (abs_le.1 (h.2 y)).2, s.σ.mass_nonneg Y]

theorem ν_le_gap (h : s.IsTest t) (y : s.Has Y) : 100 * s.ν t Y + s.σ.mass Y ≤ 200 * s.σ.mass (s.σ.hi (-(17 / 10)) Y) := by
  obtain ⟨a, b⟩ := s.mem_cut (-(17 / 10)) y.2
  have l := ν_le_low h a (y.1.1.between_lo _).mono
  rw [h.ν_add (s.σ.isExt ..) a y.2 b, s.σ.mass_cuts (s.σ.cuts (-(17 / 10)) Y)]
  generalize s.σ.hi _ Y = Z at *
  unfold Class.ν at *
  linarith [(abs_le.1 (h.2 b)).2, s.σ.mass_nonneg Z, (abs_le.1 ((s.σ.abs_proj_le 0 Z).trans (s.σ.norm_Z_le _))).2]

namespace Probe
variable (p : s.Probe X) (e : s.Scalar)

abbrev quot (Q : s.Quot p.Y) : s.Probe X := ⟨p.v ≫ s.A.map Q.q, Q.has, p.spans.quot Q.tri Q.sub.1.2⟩

theorem exists_image : ∃ (Q : s.Quot p.Y) (f : _), f ≫ Q.i = e.app p.Y ∧ s.Spans s.A (p.v ≫ s.A.map f) ∧ ∀ {W} (k : _ ⟶ W), (∀ i, arrow X (e.mul i) ≫ k = 0) →
    s.width (arrow X <| e.mul ·) (p.v ≫ s.A.map f) + s.width (arrow X · ≫ k) (p.quot Q).v ≤ s.width (arrow X) p.v := by
  obtain ⟨Q, w, eq, spans⟩ := Scene.exists_span (p.v ≫ s.A.map (e.app p.Y)) p.has
  obtain ⟨f, hf⟩ := Q.tri.lift (e.app p.Y) (p.spans Q.has.unit Q.has.1.1 _ (by rw [Functor.map_comp, ← reassoc_of% eq, ← Functor.map_comp, Q.tri.zero]; simp))
  have := s.first.mono Q.tri Q.has.1.1.mono; have := s.second.mono Q.tri Q.has.1.1.mono
  obtain rfl : p.v ≫ s.A.map f = w := by rw [← cancel_mono (s.A.map Q.i), eq, ← hf]; simp
  refine ⟨Q, f, hf, spans, fun k z => ?_⟩
  let F i := biprod.lift (arrow X i) (p.v ≫ s.act _ i)
  have l := Among.add_le (f := F) (f' := (F <| e.mul ·)) (fun _ _ h _ => h _) (biprod.map k (s.B.map Q.q))
  have g i : F (e.mul i) = biprod.lift (arrow X (e.mul i)) ((p.v ≫ s.A.map f) ≫ s.act _ i) ≫ biprod.map (𝟙 _) (s.B.map Q.i) := by
    rw [Scene.graph_map Q.sub.unit p.has.unit, eq, Category.assoc, e.act p.has.unit, Category.comp_id]
  have o : reach (fun i => F (e.mul i) ≫ biprod.map k (s.B.map Q.q)) ≤ 0 :=
    (reach_le (0 : (0 : C) ⟶ _) fun i => ⟨0, by rw [g]; ext <;> simp [z, ← Functor.map_comp, Q.tri.zero]⟩).trans (by simp)
  grw [o, add_zero] at l
  simp only [g, reach_comp_mono] at l
  simpa only [F, Scene.graph_map p.has.unit Q.has.unit] using! l

variable (h : s.IsTest t)
include h

theorem exists_better {κ : Type*} [Finite κ] {u : κ → s.Scalar} {k : κ → (src X ⟶ src X)} (comm : ∀ j i, arrow X ((u j).mul i) = k j ≫ arrow X i) :
    ∃ q : s.Probe X, p.value t ≤ q.value t ∧ s.σ.above (-(8 / 5)) q.Y ∧ ∀ j, k j ≫ q.v = q.v ≫ s.A.map ((u j).app _) := by
  classical
  have := Fintype.ofFinite κ
  have key (q : s.Probe X) (Q : s.Quot q.Y) {j} (e : (q.v ≫ s.A.map ((u j).app _) - k j ≫ q.v) ≫ s.A.map Q.q = 0) :
      k j ≫ (q.quot Q).v = (q.quot Q).v ≫ s.A.map ((u j).app _) := by
    rw [Category.assoc, ← Functor.map_comp, (u j).natural q.has.unit Q.has.unit, eq_comm]; simpa [sub_eq_zero] using e
  obtain ⟨q, l, z⟩ : ∃ q : s.Probe X, p.value t ≤ q.value t ∧ ∀ j ∈ Finset.univ, k j ≫ q.v = q.v ≫ s.A.map ((u j).app _) := by
    induction (.univ : Finset κ) using Finset.induction with
    | empty => exact ⟨p, le_rfl, by simp⟩
    | insert j _ _ i =>
      obtain ⟨q, l, z⟩ := i
      obtain ⟨Q, w, eq, spans⟩ := Scene.exists_span (q.v ≫ s.A.map ((u j).app _) - k j ≫ q.v) q.has
      refine ⟨q.quot Q, l.trans ?_, (Finset.forall_mem_insert ..).2 ⟨key q Q (by rw [← eq]; simp [← Functor.map_comp, Q.tri.zero]), fun j m => key q Q (by simp [z j m])⟩⟩
      have := s.second.mono Q.tri Q.has.1.1.mono
      let F i := biprod.lift (arrow X i) (q.v ≫ s.act _ i)
      have g i : (w ≫ s.act _ i) ≫ s.B.map Q.i ≫ biprod.inr = F ((u j).mul i) - k j ≫ F i := by
        ext <;> simp [F, comm, ← s.natural Q.sub.unit q.has.unit, reassoc_of% eq, (u j).act q.has.unit]
      have l := Among.add_le (f := F) (f' := fun i => (w ≫ s.act _ i) ≫ s.B.map Q.i ≫ biprod.inr) (fun _ _ h i => by beta_reduce; rw [g]; simp [h])
        (biprod.map (𝟙 _) (s.B.map Q.q))
      grw [reach_le (f := fun i => ((w ≫ s.act _ i) ≫ s.B.map Q.i ≫ biprod.inr) ≫ biprod.map (𝟙 (tgt X)) (s.B.map Q.q)) (0 : (0 : C) ⟶ _)
        fun i => ⟨0, by ext <;> simp [← Functor.map_comp, Q.tri.zero]⟩, reach_comp_mono] at l
      simp only [F, Scene.graph_map q.has.unit Q.has.unit, Category.comp_id, RamanujanBound.rank_zero] at l
      unfold value Scene.width
      linarith [h.ν_quot q.has Q, h.ν_le_hi Q.sub, s.bounded Q.sub spans, mul_le_mul_of_nonneg_left l s.pos]
  have m := Class.mem_cut (-(8 / 5)) q.has.2
  let Q : s.Quot q.Y := ⟨s.σ.isTri (-(8 / 5)) _, ⟨⟨q.has.1.1.lo _, (s.σ.below_lo ..).mono⟩, m.1⟩, (q.has.1.2.between_hi _).mono, m.2⟩
  refine ⟨q.quot Q, l.trans ?_, s.σ.above_hi .., fun j => key q Q (by simp [z j])⟩
  have k : s.width (arrow X) (q.quot Q).v ≤ s.width (arrow X) q.v := by
    simpa only [Scene.graph_map q.has.unit Q.has.unit, Category.comp_id] using!
      reach_comp_le (fun i => biprod.lift (arrow X i) (q.v ≫ s.act _ i)) (biprod.map (𝟙 _) (s.B.map Q.q))
  unfold value; linarith [h.ν_quot q.has Q, mul_le_mul_of_nonneg_left k s.pos, ν_le_low h Q.sub.2 (q.has.1.1.between_lo _), s.σ.mass_nonneg Q.N]

theorem mass_cone_le (high : s.σ.above (-(8 / 5)) p.Y) {k : tgt X ⟶ tgt X} (comm : ∀ i, arrow X (e.mul i) = arrow X i ≫ k) :
    s.σ.mass (cone (e.app p.Y)) ≤ 2600 * (s.K * (len (tgt X) - rank k) + (s.size t X - p.value t)) := by
  have := pi_lt_d2; have := pi_gt_d2
  obtain ⟨Q, f, eq, spans, l⟩ := p.exists_image e
  have w : s.width (arrow X) (p.v ≫ s.A.map f) + rank k ≤ s.width (arrow X <| e.mul ·) (p.v ≫ s.A.map f) + len (tgt X) := by
    have := reach_le_comp (fun i => biprod.lift (arrow X i) ((p.v ≫ s.A.map f) ≫ s.act _ i)) (biprod.map k (s.B.map (𝟙 Q.N)))
    simp only [Scene.graph_map Q.sub.unit Q.sub.unit] at this
    simpa [Scene.width, comm, ← add_assoc] using this
  have b : s.σ.Between (-(13 / 4) - 3 / 2) (-(13 / 4) + 3 / 2) (cone f) := ⟨(ext_cone f).rot.above₂ Q.sub.1.1.mono (high.shift 1),
    (spans.below (tri_cone f) p.has.1.2 (s.right (ext_cone f) p.has.unit Q.sub.unit) (by simp [← Functor.map_comp, (tri_cone f).zero])).mono⟩
  have m : s.σ.mass (cone f) ≤ 25 * s.σ.mass Q.M := by
    linarith [mass_le_wide b, s.σ.proj_additive (-(13 / 4)) (ext_cone f), s.σ.proj_additive (-(13 / 4)) Q.tri.isExt, s.σ.mass_nonneg Q.M,
      (abs_le.1 ((s.σ.abs_proj_le (-(13 / 4)) Q.M).trans (s.σ.norm_Z_le _))).1]
  have sum : s.σ.mass (cone (e.app p.Y)) ≤ s.σ.mass (cone f) + s.σ.mass Q.M :=
    s.σ.isNorm.le_add ⟨_, _, _, (Triangulated.someOctahedron eq (tri_cone f).choose_spec Q.tri.choose_spec (tri_cone _).choose_spec).mem⟩
  have best := le_size h ⟨_, Q.sub, spans⟩
  have ν := ν_le_gap h Q.has
  unfold value at *
  linarith [mul_le_mul_of_nonneg_left (add_le_add w (l (0 : _ ⟶ (0 : C)) (by simp))) s.pos, h.ν_quot p.has Q, s.σ.mass_nonneg Q.M,
    mass_le_width (arrow X · ≫ (0 : _ ⟶ (0 : C))) Q.has (p.quot Q).spans]

end Probe

theorem size_le_long (h : s.IsTest t) (h₀ : s.IsTest t₀) {κ α : Type*} [Finite κ] [Fintype α] {u : κ → s.Scalar} {e : α → s.Scalar} {c : α → ℝ} (pos : ∀ j, 0 ≤ c j)
    {f : κ → (src X ⟶ src X)} {k : α → (tgt X ⟶ tgt X)} (left : ∀ j i, arrow X ((u j).mul i) = f j ≫ arrow X i) (right : ∀ j i, arrow X ((e j).mul i) = arrow X i ≫ k j)
    (slight : ∀ p : s.Probe X, (∀ j, f j ≫ p.v = p.v ≫ s.A.map ((u j).app _)) → t p.Y - t₀ p.Y ≤ ∑ j, c j * s.σ.mass (cone ((e j).app p.Y))) :
    s.size t X ≤ s.size t₀ X + 2600 * s.K * ∑ j, c j * (len (tgt X) - rank (k j)) := by
  have : 0 ≤ ∑ j, c j := Finset.sum_nonneg fun j _ => pos j
  suffices s.size t X ≤ (s.size t₀ X + 2600 * (s.K * ∑ j, c j * (len (tgt X) - rank (k j)) + (∑ j, c j) * s.size t X)) / (1 + 2600 * ∑ j, c j) by
    rw [le_div_iff₀ (by positivity)] at this; linarith
  refine size_le fun p => ?_
  obtain ⟨q, l, high, z⟩ := p.exists_better h left
  have a := le_size h₀ q
  have b : t q.Y - t₀ q.Y ≤ 2600 * (s.K * ∑ j, c j * (len (tgt X) - rank (k j)) + (∑ j, c j) * (s.size t X - q.value t)) := by
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact (slight q z).trans (Finset.sum_le_sum fun j _ => by linarith [mul_le_mul_of_nonneg_left (q.mass_cone_le (e j) h high (right j)) (pos j)])
  refine l.trans ((le_div_iff₀ (by positivity)).2 ?_)
  simp only [Probe.value, Class.ν] at a b ⊢
  linarith

theorem size_mean {κ : Type*} [Fintype κ] [Nonempty κ] {τ : κ → D → ℝ} (h : ∀ k, s.IsTest (τ k)) (le : ∀ Y, s.Has Y → Fintype.card κ * t Y ≤ ∑ k, τ k Y) :
    Fintype.card κ * s.size t X ≤ ∑ k, s.size (τ k) X := (le_div_iff₀' (by positivity)).1 <| size_le fun p => (le_div_iff₀' (by positivity)).2 <| by
  refine le_trans ?_ (Finset.sum_le_sum fun k _ => le_size (h k) p)
  simp only [Probe.value, Class.ν, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith [le _ p.has]

end FormsAsCovers.Summit.Far.Lift.Rule
