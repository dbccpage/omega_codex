import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.JoinsAndMeets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.Sylvester
import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
import Mathlib.CategoryTheory.Abelian.FunctorCategory

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Far.Lift
open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing Real Robustness.Ranks ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  {C : Type*} [Category C] [Abelian C] [Length C] {ι : Type}

variable (ι C) in
abbrev Rep := WalkingParallelFamily ι ⥤ C

abbrev src (X : Rep C ι) : C := X.obj .zero
abbrev tgt (X : Rep C ι) : C := X.obj .one
abbrev arrow (X : Rep C ι) (i : ι) : src X ⟶ tgt X := X.map (WalkingParallelFamily.Hom.line i)

variable {N X X' : Rep C ι}

@[reassoc] theorem arrow_comm (f : X ⟶ X') (i) : arrow X i ≫ f.app .one = f.app .zero ≫ arrow X' i := f.naturality _

abbrev homMk (a : src X ⟶ src X') (b : tgt X ⟶ tgt X') (h : ∀ i, arrow X i ≫ b = a ≫ arrow X' i) : X ⟶ X' where
  app | .zero => a | .one => b
  naturality := by
    rintro _ _ (_ | i)
    exacts [by erw [X.map_id, X'.map_id]; simp, h i]

theorem exact_app (f : N ⟶ X) (l) : (ShortComplex.mk (f.app l) ((cokernel.π f).app l) (congr_app (cokernel.condition f) l)).Exact :=
  (ShortComplex.exact_cokernel f).map ((evaluation _ C).obj l)

theorem len_coker (f : N ⟶ X) (l) : len ((cokernel f).obj l) = len (X.obj l) - rank (f.app l) := by
  have := len_of_exact (exact_app f l)
  simp only [rank_of_epi ((cokernel.π f).app l)] at this; linarith

theorem zero_of_coker (f : N ⟶ X) {l T W} {k : T ⟶ X.obj l} {u : X.obj l ⟶ W} (z : k ≫ (cokernel.π f).app l = 0) (e : f.app l ≫ u = 0) : k ≫ u = 0 :=
  (exact_app f l).comp_eq_zero z e

theorem rank_of_coker (f : N ⟶ X) {l T W} {k : T ⟶ X.obj l} {u : X.obj l ⟶ W} (z : k ≫ (cokernel.π f).app l = 0) (e : k ≫ u = 0) :
    rank k ≤ rank (f.app l) - rank (f.app l ≫ u) := by
  obtain ⟨_, p, _, x, h⟩ := (exact_app f l).exact_up_to_refinements k z
  have := rank_frobenius x (f.app l) u
  dsimp only at h
  rw [← reassoc_of% h, ← h, e] at this; simp at this; linarith

variable (ι D C) in
structure Rule extends Scene D C ι where
  K : ℝ
  pos : 0 ≤ K
  bounded {Y : D} {V : C} {v : V ⟶ A.obj Y} : toClass.Has Y → toClass.Spans A v → 2 * σ.mass (σ.hi (-(17 / 10)) Y) ≤ K * reach (v ≫ act Y ·)

namespace Rule
variable (s : Rule D C ι) {t t' : D → ℝ} {x : ℝ}

structure Probe (X : Rep C ι) where
  {Y : D}
  v : src X ⟶ s.A.obj Y
  has : s.Has Y
  spans : s.Spans s.A v

def zeroTestObject (X) : s.Probe X := ⟨(0 : _ ⟶ s.A.obj 0), .zero, fun _ _ _ _ _ => (isZero_zero _).eq_of_src ..⟩

instance : Nonempty (s.Probe X) := ⟨s.zeroTestObject X⟩

def Probe.value {s : Rule D C ι} (t : D → ℝ) (p : s.Probe X) : ℝ := s.ν t p.Y + s.K * (len (tgt X) - s.width (arrow X) p.v)

def size (t : D → ℝ) (X : Rep C ι) : ℝ := ⨆ p : s.Probe X, p.value t

variable {s}

theorem size_le (h : ∀ p : s.Probe X, p.value t ≤ x) : s.size t X ≤ x := ciSup_le h

variable (h : s.IsTest t)
include h

theorem value_le (p : s.Probe X) : p.value t ≤ s.K * len (tgt X) := by
  have := s.pos
  have l : reach (p.v ≫ s.act _ ·) ≤ s.width (arrow X) p.v := by simpa using! reach_comp_le (fun i => biprod.lift (arrow X i) (p.v ≫ s.act _ i)) biprod.snd
  grw [Probe.value, h.ν_le_hi p.has, s.bounded p.has p.spans, l]; linarith

theorem le_size (p : s.Probe X) : p.value t ≤ s.size t X := le_ciSup ⟨_, Set.forall_mem_range.2 (value_le h)⟩ p

theorem size_le_len (X) : s.size t X ≤ s.K * len (tgt X) := size_le (value_le h)

theorem size_nonneg (X) : 0 ≤ s.size t X := (le_size h (s.zeroTestObject X)).trans' <| add_nonneg h.ν_zero.ge <| mul_nonneg s.pos <| sub_nonneg.2 <|
  (reach_le_len _).trans (by simp [zeroTestObject, len_of_isZero (s.B.map_isZero (isZero_zero _))])

theorem size_mono (f : X ⟶ X') [Epi f] : s.size t X' ≤ s.size t X := size_le fun p => by
  have := s.pos
  have l : s.width (arrow X) (f.app _ ≫ p.v) ≤ s.width (arrow X') p.v + (len (tgt X) - len (tgt X')) := by
    have k := reach_le_comp (fun i => biprod.lift (arrow X i) ((f.app _ ≫ p.v) ≫ s.act _ i)) (biprod.map (f.app _) (s.B.map (𝟙 _)))
    simp only [Scene.graph_map p.has.unit p.has.unit] at k
    rw [← Scene.width_epi (f.app .zero) (arrow X')]
    simp [Scene.width, rank_of_epi] at k ⊢; linarith
  grw [← le_size h ⟨f.app _ ≫ p.v, p.has, p.spans.epi _⟩]; unfold Probe.value; grw [l]; linarith

theorem size_comp (h' : s.IsTest t') (le : ∀ ⦃Y⦄, s.Has Y → t Y ≤ t' Y) (f : N ⟶ X) (g : X ⟶ X') :
    s.size t X' + s.size t' (cokernel f) ≤ s.size t' X + s.size t (cokernel (f ≫ g)) := by
  refine le_sub_iff_add_le.1 (size_le fun p => le_sub_comm.1 (size_le fun p' => ?_))
  obtain ⟨J, w, Q, j, sw, ν, kill, width⟩ := Scene.exists_join h' (g.app _) p.v p.has p'.has (p'.spans.epi ((cokernel.π f).app _))
  obtain ⟨v, e⟩ := (exact_app (f ≫ g) .zero).desc' (p.v ≫ s.A.map Q.q) (by
    simpa using kill (f.app _) (by rw [← NatTrans.comp_app_assoc, cokernel.condition]; simp))
  dsimp only at e
  have k := width (arrow X) (arrow X') (g.app _) ((cokernel.π f).app _) ((cokernel.π (f ≫ g)).app _) (arrow_comm g)
    (fun k z => zero_of_coker f z ((Category.assoc ..).symm.trans (congr_app (cokernel.condition (f ≫ g)) _))) fun k => rank_of_coker f
  simp only [arrow_comm, ← e, Scene.width_epi] at k
  have a := le_size h' ⟨w, j, sw⟩
  have b := le_size h ⟨v, Q.has, (e ▸ p.spans.quot Q.tri Q.sub.1.2).of_comp⟩
  simp only [Probe.value, len_coker, NatTrans.comp_app] at a b ⊢
  linarith [mul_le_mul_of_nonneg_left k s.pos, h.ν_quot p.has Q, show s.ν t Q.N ≤ s.ν t' Q.N from add_le_add le_rfl (le Q.sub)]

theorem exists_quot (q : X ⟶ X') [Epi q] {Y} (y : s.Has Y) (φ : X ⟶ parallelFamily (s.act Y)) (lt : s.size t X - s.size t X' < x) :
    ∃ Q : s.Quot Y, s.ν t Q.N < x ∧ ∀ {T} (k : T ⟶ src X), k ≫ q.app _ = 0 → k ≫ φ.app .zero ≫ s.A.map Q.q = 0 := by
  obtain ⟨p, l⟩ := exists_lt_of_lt_ciSup (sub_lt_comm.1 lt)
  obtain ⟨J, w, Q, j, sw, ν, kill, width⟩ := Scene.exists_join h (𝟙 _) (φ.app .zero) y p.has (p.spans.epi (q.app _))
  refine ⟨Q, ?_, fun k z => by simpa using kill k (by simp [reassoc_of% z])⟩
  have k := width (x := 0) (arrow X) (arrow X) (𝟙 _) (q.app _) (q.app _) (by simp) (by simp) (by simp +contextual)
  have a : s.width (arrow X) (Y := Y) (φ.app .zero) ≤ reach (arrow X) :=
    (congrArg reach (funext fun _ => by ext <;> simp)).trans_le (reach_comp_le _ (biprod.lift (𝟙 _) (φ.app .one)))
  have b := Scene.left_le_width (arrow X · ≫ q.app _) (φ.app .zero ≫ s.A.map Q.q)
  have c := reach_le_comp (arrow X) (q.app _); have d := le_size h ⟨w, j, sw⟩
  simp only [arrow_comm, Scene.width_epi, rank_of_epi, Probe.value] at k b c d l
  linarith [mul_le_mul_of_nonneg_left (show s.width (arrow X) w + len (tgt X') ≤ s.width (arrow X') p.v + len (tgt X) by linarith) s.pos]

theorem isSylvester : IsSylvester (s.size t) := ⟨fun f _ => size_mono h f,
  fun {X} z => ((size_le_len h X).trans_eq (by rw [len_of_isZero (z.obj _), mul_zero])).antisymm (size_nonneg h X), size_comp h h fun _ _ => le_rfl⟩

end Rule
end FormsAsCovers.Summit.Far.Lift
