import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.FreeAbelianGroups

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Filter Carrier Index

variable {I : Index} {A B : Carrier I} {S : Type*} [Plots I S] {n : I.N} {J V : I → Type}

theorem Index.N.exists_out_eq (n : I.N) {k : I → ℕ} (h : ∀ᶠ i in I.𝒰, k i ≤ n.out i) : ∃ j : I.N, ∀ᶠ i in I.𝒰, j.out i = k i :=
  ⟨_, N.out_mk (n.is_out.tame.of_le (h.mono fun _ h => by simpa using h))⟩

theorem Index.N.eventually_forall_lt (n : I.N) {Q : I → ℕ → Prop} (h : ∀ j < n, ∀ᶠ i in I.𝒰, Q i (j.out i)) :
    ∀ᶠ i in I.𝒰, ∀ k < n.out i, Q i k :=
  Index.eventually_forall.2 fun k => Ultrafilter.eventually_imp.2 fun lt => by
    obtain ⟨j, e⟩ := n.exists_out_eq (lt.mono fun _ => le_of_lt)
    filter_upwards [e, h j (N.lt_iff_out.2 ((e.and lt).mono fun _ h => h.1 ▸ h.2))] with i e h using e ▸ h

theorem Plots.IsPlot.exists_ge {p : I.Seq J → I.N} (h : IsPlot p) : ∃ n, ∀ j, p j ≤ n := by
  rcases isEmpty_or_nonempty (I.Seq J) with e | ⟨⟨x⟩⟩
  · exact ⟨0, e.elim⟩
  have : ∀ i, Nonempty (J i) := fun i => ⟨x i⟩
  obtain ⟨g, h⟩ := h
  obtain ⟨t, tame, -, le⟩ := I.tame_uniform fun x => (h x).tame
  exact ⟨(I.st t).ceil, fun j => N.val_le.1 (((h j).le tame.is (le.mono fun _ k => le_of_abs_le (k _))).trans (K.le_ceil _))⟩

theorem Indexed.exists_lists {f : S → I.N → ∀ i, V i} (h : Indexed fun z : S × I.N => f z.1 z.2) (n : I.N) {p : I.Seq J → S}
    (hp : IsPlot p) : ∃ r : ∀ i, J i → ℕ → V i, ∀ x : I.Seq J, ∀ j ≤ n, ∀ᶠ i in I.𝒰, f (p x) j i = r i (x i) (j.out i) := by
  choose c hc using fun z : I.Seq fun i => J i × ℕ =>
    n.exists_out_eq (k := fun i => min (z i).2 (n.out i)) (.of_forall fun _ => min_le_right _ _)
  have ic : Internal c := (indexed_id.map fun i z => min z.2 (n.out i)).internalN hc
  obtain ⟨g, hg⟩ := h.plot (p := fun z => (p fun i => (z i).1, c z))
    ⟨Plots.comp (fun _ => Prod.fst) (fun _ => .of_forall fun _ => rfl) hp, ic.isPlot⟩
  refine ⟨fun i x k => g i (x, k), fun x j le => ?_⟩
  have : (c fun i => (x i, j.out i)) = j :=
    N.eq_iff_out.2 (((hc _).and (N.le_iff_out.1 le)).mono fun _ h => h.1.trans (min_eq_left h.2))
  exact (hg fun i => (x i, j.out i)).mono fun i e => .trans (congrArg (f (p x) · i) this.symm) e

theorem Indexed.exists_list {f : I.N → ∀ i, V i} (h : Indexed f) (n : I.N) :
    ∃ r : ∀ i, ℕ → V i, ∀ j ≤ n, ∀ᶠ i in I.𝒰, f j i = r i (j.out i) :=
  let ⟨r, h⟩ := (h.comp (k := fun z : I.N × I.N => z.2) (by fun_prop)).exists_lists (f := fun _ => f) (J := fun _ => Unit) n
    (Plots.const 0)
  ⟨fun i => r i (), h fun _ => ()⟩

theorem Internal.indexedHom {f : S → A.Hom B} (h : Internal f) : Indexed fun x => (f x).out := ⟨h.plot⟩
theorem Internal.indexedPoint {α : S → Point A} (h : Internal α) : Indexed fun x => (α x).out := ⟨h.plot⟩

theorem Indexed.internalHom {k : S → ∀ i, A i →+ B i} {f : S → A.Hom B} (h : Indexed k)
    (e : ∀ x, ∀ᶠ i in I.𝒰, (f x).out i = k x i) : Internal f := ⟨(h.congr e).plot⟩

theorem Indexed.internalPoint {k : S → ∀ i, A i} {α : S → Point A} (h : Indexed k) (e : ∀ x, ∀ᶠ i in I.𝒰, (α x).out i = k x i) :
    Internal α := ⟨(h.congr e).plot⟩

namespace Carrier

theorem short_of_proj {x : ∀ i, A i} (h : ∀ j, (int I).Short fun i => (Hom.proj A j).out i (x i)) : A.Short x := by
  choose j hj using fun i => Finite.exists_max fun k : Option (A.J i) => |k.elim 0 (A.coord i (x i))|
  exact ⟨_, (short_int.1 (h j)).abs, .of_forall fun i k => (hj i (some k)).trans_eq (congrArg _ (Hom.proj_out j i _).symm)⟩

theorem proj_pow (j : ∀ i, Option ((A.pow n).J i)) : ∃ k, ∀ᶠ i in I.𝒰, ∀ x,
    (Hom.proj (A.pow n) j).out i x = ((Hom.proj A fun i => (j i).map Prod.snd).comp (.eval A n k)).out i x := by
  obtain ⟨k, e⟩ := n.exists_out_eq (k := fun i => (j i).elim 0 (·.1)) (.of_forall fun i => by cases j i <;> simp)
  refine ⟨k, e.mono fun i e x => ?_⟩
  rw [Hom.comp_out, Hom.proj_out, Hom.proj_out]
  rcases h : j i with _ | ⟨⟨a, lt⟩, b⟩
  · rfl
  · obtain rfl : k.out i = a := by simpa [h] using e
    rw [Hom.eval_out lt]; rfl

theorem proj_eval (j : ∀ i, Option (A.J i)) {k} (lt : k < n) : ∃ j' : ∀ i, Option ((A.pow n).J i), ∀ᶠ i in I.𝒰,
    (j' i).map Prod.snd = j i ∧ ∀ x, (Hom.proj (A.pow n) j').out i x = ((Hom.proj A j).comp (.eval A n k)).out i x := by
  refine ⟨fun i => if h : k.out i < n.out i then (j i).map (⟨_, h⟩, ·) else none, (N.lt_iff_out.1 lt).mono fun i h => ?_⟩
  simp only [Hom.comp_out, Hom.proj_out, Hom.eval_out h, h, dite_true]
  cases j i <;> exact ⟨rfl, fun _ => rfl⟩

theorem short_of_eval {x : ∀ i, (A.pow n) i} (h : ∀ j < n, A.Short fun i => (Hom.eval A n j).out i (x i)) : (A.pow n).Short x :=
  short_of_proj fun j => by
    obtain ⟨k, e⟩ := proj_pow j
    refine ((Hom.proj A _).short (x := fun i => (Hom.eval A n k).out i (x i)) ?_).congr (e.mono fun _ e => e _)
    exact (lt_or_ge k n).elim (h k) fun le => Short.zero.congr ((N.le_iff_out.1 le).mono fun _ le => by simp [Hom.eval, le.not_gt])

theorem Hom.out_eq_of_points {f g : A.Hom B} (h : ∀ α : Point A, f α = g α) : ∀ᶠ i in I.𝒰, ∀ x, f.out i x = g.out i x := by
  classical
  let e (i) (j : Option (A.J i)) : A i := j.elim 0 fun j => (A.coord i).symm (Pi.single j 1)
  have : ∀ᶠ i in I.𝒰, ∀ j, f.out i (e i j) = g.out i (e i j) := Index.eventually_forall.2 fun j => by
    have s : A.Short fun i => e i (j i) := ⟨_, I.short_const 1, .of_forall fun i k => by
      dsimp only; cases j i <;> simp [e, Pi.single_apply]; split_ifs <;> simp⟩
    filter_upwards [Point.out_of s, Point.out_app f (.of _ s), Point.out_app g (.of _ s)] with i a b c
    rw [← a, ← b, ← c, h]
  refine this.mono fun i h x => ?_
  have : (f.out i).comp (A.coord i).symm.toAddMonoidHom = (g.out i).comp (A.coord i).symm.toAddMonoidHom :=
    AddMonoidHom.functions_ext' _ _ _ fun j => AddMonoidHom.ext_int (h (some j))
  simpa using congr($this (A.coord i x))

end Carrier
end FiniteCoverTheory.DivisibilityMarkings
