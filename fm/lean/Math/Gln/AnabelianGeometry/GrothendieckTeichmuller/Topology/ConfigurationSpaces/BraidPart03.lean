import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.T
open Filter Topology Set Classical

section
variable {X : Type} [TopologicalSpace X]
theorem discretePathClass_refl (x : X) : discretePathClass (Path.refl x) = 1 := by
  have h := ucls_path_trans (Path.refl x) (Path.refl x)
  rw [Path.refl_trans_refl] at h
  exact (mul_eq_left.1 h.symm)

theorem discretePathClass_symm {x y : X} (p : Path x y) : discretePathClass p.symm = (discretePathClass p)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← ucls_path_trans, ucls_eq_of_homotopic (Path.Homotopic.trans_symm p), discretePathClass_refl]

theorem mul_mem_discretePathClasses {x y z : X} {p q : PathGroupoidUniversalGroup X} (hq : q ∈ DiscretePathClasses y z) (hp : p ∈ DiscretePathClasses x y) :
    q * p ∈ DiscretePathClasses x z := by
  obtain ⟨q, rfl⟩ := hq
  obtain ⟨p, rfl⟩ := hp
  exact ⟨p.trans q, ucls_path_trans p q⟩

theorem inv_mem_discretePathClasses {x y : X} {p : PathGroupoidUniversalGroup X} (hp : p ∈ DiscretePathClasses x y) : p⁻¹ ∈ DiscretePathClasses y x := by
  obtain ⟨p, rfl⟩ := hp
  exact ⟨p.symm, discretePathClass_symm p⟩
end

variable {I : Type} {m : ℕ}

theorem lx_lt_iff_re_lt_or_im_lt (z w : ℂ) : lx z < lx w ↔ z.re < w.re ∨ (z.re = w.re ∧ z.im < w.im) := by
  unfold lx
  rw [Prod.Lex.toLex_lt_toLex]

def SegmentClass (x y : PlaneConfiguration I) : PathGroupoidUniversalGroup (PlaneConfiguration I) :=
  if h : ∀ t, Function.Injective (Path.segment x.1 y.1 t) then
    discretePathClass (⟨⟨fun t => ⟨Path.segment x.1 y.1 t, h t⟩, (Path.segment x.1 y.1).continuous.subtype_mk _⟩,
      Subtype.ext (Path.segment x.1 y.1).source, Subtype.ext (Path.segment x.1 y.1).target⟩ :
      Path x y)
  else 1

def OrderedRegion (o : I ≃ Fin m) (R : I → I → Prop) : Set (I → ℂ) :=
  {x | ∀ i j, o i < o j → (R i j → lx (x i) < lx (x j)) ∧ (¬ R i j → (x i).im < (x j).im)}

theorem injective_of_mem_orderedRegion {o : I ≃ Fin m} {R : I → I → Prop} {x : I → ℂ} (h : x ∈ OrderedRegion o R) :
    Function.Injective x := by
  have k : ∀ i j, o i < o j → x i ≠ x j := fun i j l e => by
    by_cases r : R i j
    · have := (h i j l).1 r
      rw [e] at this; exact lt_irrefl _ this
    · have := (h i j l).2 r
      rw [e] at this; exact lt_irrefl _ this
  intro i j e
  rcases lt_trichotomy (o i) (o j) with l | l | l
  · exact (k i j l e).elim
  · exact o.injective l
  · exact (k j i l e.symm).elim

theorem convex_orderedRegion (o : I ≃ Fin m) (R : I → I → Prop) : Convex ℝ (OrderedRegion o R) := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb _ i j l
  refine ⟨fun r => ?_, fun r => ?_⟩
  · have h1 := (hx i j l).1 r
    have h2 := (hy i j l).1 r
    rw [lx_lt_iff_re_lt_or_im_lt] at h1 h2 ⊢
    simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]
    rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
    · left; nlinarith
    · left; rw [h2]; nlinarith
    · left; rw [h1]; nlinarith
    · right; rw [h1, h2]; exact ⟨rfl, by nlinarith⟩
  · have h1 := (hx i j l).2 r
    have h2 := (hy i j l).2 r
    simp only [Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.smul_im, smul_eq_mul]
    nlinarith

theorem exists_path_orderedRegion_segmentClass {o : I ≃ Fin m} {R : I → I → Prop} {x y : PlaneConfiguration I} (hx : x.1 ∈ OrderedRegion o R)
    (hy : y.1 ∈ OrderedRegion o R) :
    ∃ γ : Path x y, (∀ t, (γ t).1 ∈ OrderedRegion o R) ∧ discretePathClass γ = SegmentClass x y := by
  have k : ∀ t, Path.segment x.1 y.1 t ∈ OrderedRegion o R := fun t =>
    (convex_orderedRegion o R).segment_subset hx hy (Path.range_segment x.1 y.1 ▸ mem_range_self t)
  unfold SegmentClass
  rw [dif_pos fun t => injective_of_mem_orderedRegion (k t)]
  exact ⟨_, k, rfl⟩

theorem discretePathClass_eq_segmentClass (convex_holds : Cvx) {o : I ≃ Fin m} {R : I → I → Prop} {x y : PlaneConfiguration I} (δ : Path x y)
    (h : ∀ t, (δ t).1 ∈ OrderedRegion o R) : discretePathClass δ = SegmentClass x y := by
  obtain ⟨γ, hγ, e⟩ := exists_path_orderedRegion_segmentClass (x := x) (y := y) (δ.source ▸ h 0) (δ.target ▸ h 1)
  let _ : Fintype I := Fintype.ofEquiv _ o.symm
  have := convex_holds (I → ℂ) (fun a => Function.Injective a) (OrderedRegion o R) (convex_orderedRegion o R)
    (fun v hv => injective_of_mem_orderedRegion hv) x (δ.trans γ.symm) (by
      rw [Path.trans_range, Path.symm_range]
      rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact h t
      · exact hγ t)
  have h2 : discretePathClass (δ.trans γ.symm) = 1 := this
  rw [ucls_path_trans, discretePathClass_symm, inv_mul_eq_one] at h2
  rw [← h2, e]

theorem segmentClass_mul_segmentClass (convex_holds : Cvx) (o : I ≃ Fin m) (R : I → I → Prop) {x y z : PlaneConfiguration I}
    (hx : x.1 ∈ OrderedRegion o R) (hy : y.1 ∈ OrderedRegion o R) (hz : z.1 ∈ OrderedRegion o R) :
    SegmentClass y z * SegmentClass x y = SegmentClass x z := by
  obtain ⟨γ, hγ, e⟩ := exists_path_orderedRegion_segmentClass hx hy
  obtain ⟨δ, hδ, e'⟩ := exists_path_orderedRegion_segmentClass hy hz
  rw [← e, ← e', ← ucls_path_trans]
  refine discretePathClass_eq_segmentClass convex_holds (o := o) (R := R) _ fun t => ?_
  have : (γ.trans δ) t ∈ range γ ∪ range δ := Path.trans_range γ δ ▸ mem_range_self t
  rcases this with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact hs ▸ hγ s
  · exact hs ▸ hδ s

def RankedConfiguration (o o' : I ≃ Fin m) : PlaneConfiguration I :=
  ⟨fun i => ⟨((o i).1 : ℝ), ((o' i).1 : ℝ)⟩, fun i j h => by
    have : ((o i).1 : ℝ) = (o j).1 := congrArg Complex.re h
    exact o.injective (Fin.ext (by exact_mod_cast this))⟩

theorem rankedConfiguration_mem {o o1 o2 : I ≃ Fin m} {R : I → I → Prop}
    (h : ∀ i j, o i < o j → (R i j → o1 i < o1 j) ∧ (¬ R i j → o2 i < o2 j)) :
    (RankedConfiguration o1 o2).1 ∈ OrderedRegion o R := fun i j l =>
  ⟨fun r => (lx_lt_iff_re_lt_or_im_lt _ _).2 (Or.inl (by
      have := (h i j l).1 r
      change ((o1 i).1 : ℝ) < (o1 j).1
      exact_mod_cast this)),
   fun r => by
      have := (h i j l).2 r
      change ((o2 i).1 : ℝ) < (o2 j).1
      exact_mod_cast this⟩

theorem rankedConfiguration_mem_orderedRegion_true (o o' : I ≃ Fin m) : (RankedConfiguration o o').1 ∈ OrderedRegion o fun _ _ => True :=
  rankedConfiguration_mem fun _ _ l => ⟨fun _ => l, fun r => (r trivial).elim⟩
theorem rankedConfiguration_mem_orderedRegion_false (o o' : I ≃ Fin m) : (RankedConfiguration o' o).1 ∈ OrderedRegion o fun _ _ => False :=
  rankedConfiguration_mem fun _ _ l => ⟨False.elim, fun _ => l⟩

theorem mem_orderedRegion_of_isRank {a : PlaneConfiguration I} {o : I ≃ Fin m} (h : IsRk a o) : a.1 ∈ OrderedRegion o fun _ _ => True :=
  fun i j l => ⟨fun _ => (h i j).1 l, fun r => (r trivial).elim⟩

theorem isRank_rankedConfiguration (o o' : I ≃ Fin m) : IsRk (RankedConfiguration o o') o := fun i j => by
  refine ⟨fun l => (rankedConfiguration_mem_orderedRegion_true o o' i j l).1 trivial, fun l => ?_⟩
  rcases lt_trichotomy (o i) (o j) with k | k | k
  · exact k
  · rw [o.injective k] at l; exact (lt_irrefl _ l).elim
  · exact (lt_asymm l ((rankedConfiguration_mem_orderedRegion_true o o' j i k).1 trivial)).elim

def RankChangeClass (o o' : I ≃ Fin m) : PathGroupoidUniversalGroup (PlaneConfiguration I) :=
  SegmentClass (RankedConfiguration o' o) (RankedConfiguration o' o') * SegmentClass (RankedConfiguration o o) (RankedConfiguration o' o)

theorem rankChangeClass_mul (convex_holds : Cvx) (o o' o'' : I ≃ Fin m)
    (h : ∀ i j, o i < o j → o' j < o' i → o'' j < o'' i) :
    RankChangeClass o' o'' * RankChangeClass o o' = RankChangeClass o o'' := by
  have k : ∀ i j, o' i < o' j → ¬ o'' i < o'' j → o i < o j := fun i j l r => by
    rcases lt_trichotomy (o i) (o j) with k | k | k
    · exact k
    · rw [o.injective k] at l; exact (lt_irrefl _ l).elim
    · exact (r (h j i k l)).elim
  have m1 : (RankedConfiguration o' o).1 ∈ OrderedRegion o' fun i j => o'' i < o'' j :=
    rankedConfiguration_mem fun i j l => ⟨fun _ => l, k i j l⟩
  have m2 : (RankedConfiguration o' o').1 ∈ OrderedRegion o' fun i j => o'' i < o'' j :=
    rankedConfiguration_mem fun i j l => ⟨fun _ => l, fun _ => l⟩
  have m3 : (RankedConfiguration o'' o').1 ∈ OrderedRegion o' fun i j => o'' i < o'' j :=
    rankedConfiguration_mem fun i j l => ⟨id, fun _ => l⟩
  have m4 : (RankedConfiguration o'' o).1 ∈ OrderedRegion o' fun i j => o'' i < o'' j :=
    rankedConfiguration_mem fun i j l => ⟨id, k i j l⟩
  unfold RankChangeClass
  rw [← segmentClass_mul_segmentClass convex_holds o'' _ (rankedConfiguration_mem_orderedRegion_true o'' o) (rankedConfiguration_mem_orderedRegion_true o'' o') (rankedConfiguration_mem_orderedRegion_true o'' o''),
    ← segmentClass_mul_segmentClass convex_holds o _ (rankedConfiguration_mem_orderedRegion_false o o) (rankedConfiguration_mem_orderedRegion_false o o') (rankedConfiguration_mem_orderedRegion_false o o'')]
  have := (segmentClass_mul_segmentClass convex_holds _ _ m1 m2 m3).trans (segmentClass_mul_segmentClass convex_holds _ _ m1 m4 m3).symm
  simp only [mul_assoc, mul_right_inj]
  simp only [← mul_assoc, mul_left_inj]
  exact this

theorem orderedRegion_mem_nhds {a : PlaneConfiguration I} {o : I ≃ Fin m} (h : IsRk a o) :
    {b : PlaneConfiguration I | b.1 ∈ OrderedRegion o fun i j => (a.1 i).re < (a.1 j).re} ∈ 𝓝 a := by
  have : Finite I := Finite.of_equiv _ o.symm
  have c : ∀ i, Continuous fun b : PlaneConfiguration I => b.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  refine eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun l => ?_
  by_cases r : (a.1 i).re < (a.1 j).re
  · have := (isOpen_lt (Complex.continuous_re.comp (c i))
      (Complex.continuous_re.comp (c j))).mem_nhds (x := a) r
    filter_upwards [this] with b hb
    exact ⟨fun _ => (lx_lt_iff_re_lt_or_im_lt _ _).2 (Or.inl hb), fun r' => (r' r).elim⟩
  · have := (isOpen_lt (Complex.continuous_im.comp (c i))
      (Complex.continuous_im.comp (c j))).mem_nhds (x := a)
      (((lx_lt_iff_re_lt_or_im_lt _ _).1 ((h i j).1 l)).resolve_left r).2
    filter_upwards [this] with b hb
    exact ⟨fun r' => (r r').elim, fun _ => hb⟩

theorem segmentClass_mul_rankChangeClass (convex_holds : Cvx) {a b : PlaneConfiguration I} {o o' : I ≃ Fin m} (h : IsRk a o) (h' : IsRk b o')
    (hb : b.1 ∈ OrderedRegion o fun i j => (a.1 i).re < (a.1 j).re) :
    SegmentClass (RankedConfiguration o' o') b * RankChangeClass o o' = SegmentClass a b * SegmentClass (RankedConfiguration o o) a := by
  have k : ∀ i j, o i < o j → ¬ o' i < o' j → ¬ (a.1 i).re < (a.1 j).re := fun i j l r r' =>
    r ((h' i j).2 ((hb i j l).1 r'))
  have m1 : (RankedConfiguration o o).1 ∈ OrderedRegion o fun i j => o' i < o' j :=
    rankedConfiguration_mem fun i j l => ⟨fun _ => l, fun _ => l⟩
  have m2 : (RankedConfiguration o' o).1 ∈ OrderedRegion o fun i j => o' i < o' j :=
    rankedConfiguration_mem fun i j l => ⟨id, fun _ => l⟩
  have m3 : a.1 ∈ OrderedRegion o fun i j => o' i < o' j := fun i j l =>
    ⟨fun _ => (h i j).1 l, fun r => (((lx_lt_iff_re_lt_or_im_lt _ _).1 ((h i j).1 l)).resolve_left (k i j l r)).2⟩
  have m4 : b.1 ∈ OrderedRegion o fun i j => o' i < o' j := fun i j l =>
    ⟨(h' i j).1, fun r => (hb i j l).2 (k i j l r)⟩
  unfold RankChangeClass
  rw [← mul_assoc, segmentClass_mul_segmentClass convex_holds o' _ (rankedConfiguration_mem_orderedRegion_true o' o) (rankedConfiguration_mem_orderedRegion_true o' o') (mem_orderedRegion_of_isRank h'),
    segmentClass_mul_segmentClass convex_holds _ _ m1 m2 m4, segmentClass_mul_segmentClass convex_holds _ _ m1 m3 m4]

end PadicSections.GrothendieckTeichmullerTheory.T
