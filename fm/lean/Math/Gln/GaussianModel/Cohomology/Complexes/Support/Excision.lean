import Gln.GaussianModel.Cohomology.Complexes.Support.Sheaves
import Mathlib.Analysis.Normed.Group.Quotient

noncomputable section
universe u
namespace GaussianCohomology
open CategoryTheory Limits Function Pretriangulated RamanujanBound RamanujanBound.Variety Cut ZeroObject
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X Z : Variety k} [X.Projective] [Z.Projective] {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R]
  (f : Map Z X) [f.Linear] [Immersion f] {S : Set X.Point}

namespace Cut
open Cx

def liesIn (S : Set X.Point) : ObjectProperty (Cx X R) := fun E => E.supp ⊆ S

instance : (liesIn (R := R) S).IsClosedUnderIsomorphisms := ⟨fun e => (supp_iso e).ge.trans⟩

instance : (liesIn (R := R) S).IsTriangulated where
  exists_zero := ⟨_, isZero_zero _, (supp_of_isZero (isZero_zero _)).trans_subset S.empty_subset⟩
  isStableUnderShiftBy n := ⟨fun E => (supp_shift E n).trans_subset⟩
  toIsTriangulatedClosed₂ := .mk' fun _ t a c => (supp_ext (isTri_of_mem t).isExt).trans (Set.union_subset c a)

theorem exists_deep (m n : ℤ) : ∃ C : ℕ, ∀ {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R] {E : Cx X R} {S}, X.supp (idealOf f) ⊆ S → isFin _ E →
    (∀ j, j ≤ n ∨ m < j → E.ExactAt j) → ∃ (F : Cx Z R) (η : E ⟶ (push R f).obj F), isFin _ F ∧ (liesIn S).trW η ∧ esize F ≤ C * esize E ∧
      ∀ G : Cx Z R, (∀ j ≤ n, G.ExactAt j) → ∀ u, ∃ v : F ⟶ G, η ≫ (push R f).map v = u := by
  let J := Module.annihilator X.A (X.O.sub (idealOf f))
  have : X.Homog J := (fun M : X.Mod => (inferInstance : X.Homog (Module.annihilator X.A M))) (X.O.sub (idealOf f))
  obtain ⟨N, cut⟩ := exists_cut_supp Z
  obtain ⟨C, cut⟩ := cut (J.map f.ring)
  obtain ⟨C', res⟩ := exists_restrict f m (n - 2 * N - 4)
  refine ⟨C * C', fun {R _ _ _ _ E S} sub fin d => ?_⟩
  obtain ⟨T⟩ := nonempty_tensor fun j l => d j (.inr l)
  obtain ⟨K, P, G, η, pull, t, ⟨i, g, tK⟩, fK, size, low⟩ := res T fin fun j l => d j (.inr l)
  have kill j : J ≤ annAt ((T.T.obj (X.O.sub (idealOf f)))⟦(1 : ℤ)⟧) j :=
    le_trans (le_of_forms fun s h => by rw [ann_id_shift, mem_ann, kills_iff_times, T.times s (Module.mem_annihilator.1 h), comp_zero]) (ann_le_annAt ..)
  obtain ⟨A, F, ⟨a, q, tA⟩, -, fF, size', lo, hi, -, -, top⟩ := cut (n - N - 1) fK fun j l => by
    rw [annAt₁₂ tK.isExt (low _ (by grind)) (low _ (by grind)), ← le_annAt_push, annAt₂₃ t.isExt.rot (d _ (by grind)) (d _ (by grind))]; exact kill j
  obtain ⟨p, rfl⟩ := tK.inv.choose_spec.desc q (Derived.perp (n - 2 * N - 3) (fun j _ => Derived.exactAt_shift.2 (low _ (by omega))) (fun j _ => hi j (by omega)) _)
  refine ⟨F, η ≫ (push R f).map p, fF, ?_, by grw [size', size]; simp [mul_assoc], fun B b u => ?_⟩
  · obtain ⟨D, _, tD⟩ := IsTri.cone (η ≫ (push R f).map p)
    obtain ⟨L, _, tL⟩ := IsTri.cone p
    obtain ⟨_, _, o, -⟩ := tK.exists_octahedron tL tA.rot.choose_spec
    obtain ⟨_, _, o', -⟩ := t.rot.choose_spec.exists_octahedron (tL.map (push R f)) tD
    have l j (_ : n ≤ j + 1) := (Derived.ExactAt.ext (j := j) o.isExt.rot (Derived.exactAt_shift.2 (lo _ (by omega))) (Derived.exactAt_shift.2 (low _ (by omega)))).push f
    rw [tD.trW_iff (liesIn S), liesIn, supp_eq (tD.isExt.fin₃ fin (KeepsFin.fin fF))]
    refine Set.iUnion_subset fun _ => (supp_H_subset (J := J ^ (2 * N + 1)) fun j _ _ => ?_).trans (by rwa [zeros_pow (by omega), ← supp_eq_zeros])
    by_cases c : j < n
    · rw [← annAt₂₃ tD.isExt (d _ (by omega)) (d _ (by omega)), le_annAt_push, Ideal.map_pow]
      exact (Ideal.pow_le_pow_right (by omega)).trans (top j (by omega))
    · rw [← annAt₁₂ o'.isExt (l _ (by omega)) (l _ (by omega))]; exact (Ideal.pow_le_self (by omega)).trans (kill j)
  · obtain ⟨v, rfl⟩ := (pull B).2 u
    obtain ⟨w, e⟩ := tA.desc (i ≫ v) (Derived.perp n (fun j _ => lo j (by omega)) b _)
    obtain ⟨x, z⟩ := tK.desc (p ≫ w - v) (by simp [← e])
    rw [Derived.perp n (fun j _ => low j (by omega)) b x, comp_zero, eq_comm, sub_eq_zero] at z
    exact ⟨w, by simp [← z]⟩

variable (S) in
def Excises (E : Cx X R) (F : Cx Z R) : Prop := isFin _ F ∧ ∃ η : E ⟶ (push R f).obj F, (liesIn S).trW η

variable {f} {A B C E : Cx X R} {F G : Cx Z R} (sub : X.supp (idealOf f) ⊆ S)
include sub

private theorem exists_deeper (e : isFin _ E) (a : isFin _ F) (b : isFin _ G) : ∃ (D : Cx Z R) (η : E ⟶ (push R f).obj D), isFin _ D ∧ (liesIn S).trW η ∧
    (∀ u, ∃ v : D ⟶ F, η ≫ (push R f).map v = u) ∧ ∀ u, ∃ v : D ⟶ G, η ≫ (push R f).map v = u :=
  have ⟨N, e'⟩ := exists_degrees e
  have ⟨M, a⟩ := exists_degrees a
  have ⟨M', b⟩ := exists_degrees b
  have ⟨D, η, d, w, _, h⟩ := (exists_deep f N (-(N + M + M' + 1))).choose_spec sub e fun j _ => (e' j (by grind)).1
  ⟨D, η, d, w, h F fun j _ => (a j (by grind)).1, h G fun j _ => (b j (by grind)).1⟩

theorem Excises.unique {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : ClassSpace Z R →L[ℝ] V} (z : ∀ M : Z.Rep R, Z.supp M ⊆ f.pt ⁻¹' S → μ M.cl = 0)
    (e : isFin _ E) : Excises f S E F → Excises f S E G → μ F.cl = μ G.cl := by
  rintro ⟨a, u, p⟩ ⟨b, u', q⟩
  obtain ⟨D, η, d, ⟨_, _, _, t, w⟩, x, y⟩ := exists_deeper sub e a b
  have key {F} (a : isFin _ F) {u} (p : (liesIn S).trW u) : (∃ v : D ⟶ F, η ≫ (push R f).map v = u) → μ F.cl = μ D.cl := by
    rintro ⟨v, rfl⟩
    obtain ⟨L, _, s⟩ := IsTri.cone v
    obtain ⟨_, _, _, t', w'⟩ := p
    obtain ⟨_, _, o, -⟩ := IsTri.exists_octahedron ⟨_, t⟩ (s.map (push R f)) ⟨_, t'⟩
    have l := s.isExt.fin₃ d a
    rw [s.isExt.cl d l, map_add, apply_cl_eq_zero l fun M h => z M (h.trans ((supp_subset_push f l).trans
      (Set.preimage_mono (o.isExt.rot.prop₂ (liesIn S) w' ((supp_shift ..).trans_subset w))))), add_zero]
  rw [key a p (x u), key b q (y u')]

theorem Excises.ext (t : IsExt A B C) (a : isFin _ A) : Excises f S B G → ∃ F L, IsExt F G L ∧ Excises f S A F ∧ Excises f S C L := by
  rintro ⟨b, u, w⟩
  obtain ⟨i, _, _, t⟩ := t
  obtain ⟨F, η, d, w', x, -⟩ := exists_deeper sub a b b
  obtain ⟨v, e⟩ := x (i ≫ u)
  obtain ⟨L, _, s⟩ := IsTri.cone v
  obtain ⟨c, h, -⟩ := MorphismProperty.compatible_with_triangulation (W := (liesIn S).trW) _ _ t ((push R f).map_distinguished _ s.choose_spec) η u w' w e.symm
  exact ⟨F, L, s.isExt, ⟨d, η, w'⟩, s.isExt.fin₃ d b, c, h⟩

end Cut

namespace ClassSpace

theorem exists_excision : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Norm R] [Neumann R] [Algebra k R] (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (S : Set X.Point), X.supp (idealOf f) ⊆ S → ∀ μ : ClassSpace Z R →L[ℝ] B, (∀ E : Z.Rep R, Z.supp E ⊆ f.pt ⁻¹' S → μ E.cl = 0) →
      ∃ ν : ClassSpace X R →L[ℝ] B, ‖ν‖ ≤ C * ‖μ‖ ∧ (∀ x, ν (push f x) = μ x) ∧ ∀ E : X.Rep R, X.supp E ⊆ S → ν E.cl = 0 := by
  obtain ⟨C, deep⟩ := exists_deep f 0 (-1)
  obtain ⟨C₁, _, norm⟩ := Cx.exists_norm_cl_le Z
  obtain ⟨C₂, _, size⟩ := Cx.exists_esize_of_le X
  refine ⟨C₁ * C * C₂, by positivity, fun R _ _ _ _ B _ _ _ S sub μ z => ?_⟩
  have ex (E : Cx X R) (e : isFin _ E) : ∃ F, Excises f S E F :=
    have o := isFin.of_isZero (isZero_zero (Cx Z R))
    have ⟨D, η, d, w, _⟩ := exists_deeper sub e o o; ⟨D, d, η, w⟩
  have : Nonempty (Cx Z R) := ⟨0⟩
  choose! r h using ex
  have add : Cx.Additive fun E => μ (r E).cl := fun A E C t a c => by
    obtain ⟨F, L, s, p, q⟩ := (h E (t.fin₂ a c)).ext sub t a
    simp only [s.cl p.1 q.1, map_add, p.unique sub z a (h A a), q.unique sub z c (h C c)]
  obtain ⟨ν, bound, e⟩ := exists_lift (μ := fun M => μ (r ((Cx.of X R).obj M)).cl) (fun _ _ _ s a _ c => add (Cx.isExt_of_short s) (Cx.isFin_of a) (Cx.isFin_of c))
    (C := C₁ * C * C₂ * ‖μ‖) (by positivity) fun M s => by
      have s := Variety.Rep.RegularFrom.isSheaf s X.ample_pol
      have m := Cx.isFin_of s
      obtain ⟨F, η, d, w, l, -⟩ := deep sub m fun j _ => Derived.exactAt_of M (by omega)
      have l := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) m.ne) l
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at l
      grw [(h _ m).unique sub z m ⟨d, η, w⟩, μ.le_opNorm, norm, l, (size R M s).1]
      exact le_of_eq (by ring)
  have val {E F} (m : isFin _ E) (p : Excises f S E F) : ν E.cl = μ F.cl := (Cx.Additive.unique (ν := fun E => ν E.cl)
    (fun _ _ _ t a c => by simp only [t.cl a c, map_add]) add (fun M s => by simp only [Cx.cl_of s, e M s]) m).trans ((h E m).unique sub z m p)
  refine ⟨ν, ν.opNorm_le_bound (by positivity) bound, DFunLike.congr_fun (ext_sheaf (S := ν ∘L push f) fun M s => ?_), fun M l => ?_⟩
  · have m := Cx.isFin_of s
    rw [← Cx.cl_of s, ContinuousLinearMap.comp_apply, ← Cx.cl_push f m]
    exact val (KeepsFin.fin m) ⟨m, 𝟙 _, MorphismProperty.id_mem ..⟩
  by_cases s : M.IsSheaf
  · have o := isZero_zero (Cx Z R)
    rw [← Cx.cl_of s, val (Cx.isFin_of s) ⟨.of_isZero o, 0, ((IsTri.id_zero _ ((Cx.push R f).map_isZero o)).rot.choose_spec.trW_iff _).2
      ((supp_shift ..).trans_subset ((supp_of_subset s).trans l))⟩, Cx.cl_of_isZero o, map_zero]
  · rw [cl_of_not s, map_zero]

variable (J : Ideal X.A) [X.Homog J] (h : X.supp (idealOf f) ⊆ X.zeros J)
include h

theorem exists_excision_map : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Norm R] [Neumann R] [Algebra k R] (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (μ : ClassSpace Z R →L[ℝ] B), (∀ w, μ (push (Z.cutMap (J.map f.ring)) w) = 0) →
      ∃ ν : ClassSpace X R →L[ℝ] B, ‖ν‖ ≤ C * ‖μ‖ ∧ (∀ x, ν (push f x) = μ x) ∧ ∀ y, ν (push (X.cutMap J) y) = 0 := by
  refine (exists_excision f).imp fun C => .imp_right fun H R _ _ _ _ B _ _ _ μ z => ?_
  obtain ⟨ν, l, e, o⟩ := H R B _ h μ fun M s => by
    obtain ⟨y, e⟩ := exists_sum_push (fun _ : Unit => Z.cutMap (J.map f.ring)) M (by simpa [Set.iUnion_const, f.zeros_map] using s)
    rw [e, Fintype.sum_unique, z]
  exact ⟨ν, l, e, apply_push_eq_zero _ (by rwa [idealOf_cutMap])⟩

theorem exists_excision_cut : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Norm R] [Neumann R] [Algebra k R] (μ : ClassSpace Z R →L[ℝ] ℝ),
    (∀ w, μ (push (Z.cutMap (J.map f.ring)) w) = 0) → ∃ ν : ClassSpace X R →L[ℝ] ℝ, ‖ν‖ ≤ C * ‖μ‖ ∧ (∀ x, ν (push f x) = μ x) ∧ ∀ y, ν (push (X.cutMap J) y) = 0 :=
  (exists_excision_map f J h).imp fun _ => .imp_right fun H R _ _ _ _ => H R ℝ

theorem exists_infDist_le : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Norm R] [Neumann R] [Algebra k R] (x : ClassSpace Z R) (y : ClassSpace (X.cut J) R),
    Metric.infDist x (.range (push (Z.cutMap (J.map f.ring)))) ≤ C * ‖push f x + push (X.cutMap J) y‖ := by
  obtain ⟨C, p, H⟩ := exists_excision_map.{1} f J h
  refine ⟨C, p, fun R _ _ _ _ x y => ?_⟩
  let A := (push (R := R) (Z.cutMap (J.map f.ring))).range.topologicalClosure
  have : IsClosed (A : Set (ClassSpace Z R)) := isClosed_closure
  obtain ⟨ν, l, e, o⟩ := H R (ClassSpace Z R ⧸ A) (A.mkQ.mkContinuous 1 fun x => by simpa using Submodule.Quotient.norm_mk_le A x)
    fun w => (Submodule.Quotient.mk_eq_zero A).2 (subset_closure ⟨w, rfl⟩)
  grw [LinearMap.mkContinuous_norm_le _ zero_le_one, mul_one] at l
  refine le_trans ?_ (ν.le_of_opNorm_le l _)
  rw [map_add, e, o, add_zero, ← Metric.infDist_closure]
  exact (QuotientAddGroup.norm_mk (S := A.toAddSubgroup) x).ge

end ClassSpace

omit [X.Projective] in
theorem Cut.supp_ideal_subset {I J : Ideal X.A} (h : J * I ≤ X.torsion X.A) : X.supp I ⊆ X.zeros J := fun x m _ j => by_contra fun n =>
  notMem_supp_iff_killed.2 (fun i : I => x.killed_of_smul n (x.torsion_le_killed ((map_mem_torsion_iff I.injective_subtype).1 (h (Ideal.mul_mem_mul j i.2))))) m

end GaussianCohomology
