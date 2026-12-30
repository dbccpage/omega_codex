import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.CoxDivisorEquations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.PointClass

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Lift.Wider
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Worlds Filter
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Bound.Flat (Values)
open scoped Grand.GradedComplexes

variable {P A J : Type} [Divisors P] {d : ℕ} [NeZero d] [Ring A] {F : Tests.Filtration (Summit.convex P) d A} {H : (Summit.convex P).Convex} [Fintype J] {u : J → P → ℝ}
  {x : J → ℕ → A} {X Y : Part (F.rich H)} {𝒰 : Set (Lift.Chart (F.rich H))} {g : Deg H} {w : ℝ}

variable (u) in
def IsPolar (g : P → ℝ) : Prop := 0 ≤ g ∧ ∃ M : ℕ, g ≤ M • ∑ j, (-u j ⊔ 0)

theorem Under.of_monomials (roots : ∀ j, ∀ k > (0 : ℕ), IsMonomial F ((k : ℝ)⁻¹ • u j) (x j k)) (convex : ∀ j, IsConvex (-u j)) (mem : ∀ j, u j ∈ Deg H ∧ u j ⊔ 0 ∈ Deg H)
    (eq : Y.D.h = X.D.h + g) (le : IsPolar u g.1) (sub : X.D.charts ⊆ 𝒰 ∧ Y.D.charts ⊆ 𝒰)
    (charts : ∀ c ∈ 𝒰, c.u = (F.cox H).form c.u.g ∧ IsPolar u c.u.g.1 ∧ Dom (F.rich H) ((huge d)⁻¹ • Y.D.h) c.u.g) (tiny : w ∈ Set.Icc 0 (huge d)⁻¹)
    (close : ∀ (V : Values) {E}, X.D.Has E → Inv 𝒰 E → Y.D.Has E → |X.t V E - Y.t V E| ≤ w * size X.D.h E)
    (inside : ∀ (V : Values) {E : (F.axes H).Mod V.R}, Inv 𝒰 E → Y.D.Has E → ∀ j (f : Frac (F.rich H)), f.IsPencil (u j) (x j 1) → IsIso (Shear.sec f.1.u.cen f.1.u.g E)) :
    Under w X Y ((F.cox H).form g) 𝒰 := by
  have (j) (k : ℕ) (p : 0 < k) : ∃ f : Frac (F.rich H), f.IsPencil ((k : ℝ)⁻¹ • u j) (x j k) := have z : 0 ≤ (k : ℝ)⁻¹ := by positivity
    (roots j k p).exists_pencil (smul_neg (k : ℝ)⁻¹ (u j) ▸ Divisors.smul_mem z (convex j)) (Submodule.smul_mem _ _ (mem j).1)
      (by convert Submodule.smul_mem _ (k : ℝ)⁻¹ (mem j).2; ext; simp [mul_max_of_nonneg _ _ z])
  choose f is using this
  have one (j) : (f j 1 one_pos).IsPencil (u j) (x j 1) := by simpa using is j 1 one_pos
  have flat {g : Deg H} (h : IsPolar u g.1) : Flattens (.range (f · 1 one_pos |>.1)) ((F.cox H).form g) := by
    obtain ⟨pos, M, l⟩ := h
    let S : AddSubmonoid (Deg H) := ⟨⟨{p | 0 ≤ p.1 ∧ (F.cox H).form p ∈ Submonoid.closure (Lift.Chart.u '' .range (f · 1 one_pos |>.1))},
      fun a b => ⟨add_nonneg a.1 b.1, by rw [(F.cox H).form_add a.1 b.1]; exact mul_mem a.2 b.2⟩⟩, le_rfl, by rw [(F.cox H).form_zero]; exact one_mem _⟩
    refine flattens_form _ (S.nsmul_mem (S.sum_mem (t := .univ) (f := (f · 1 one_pos |>.1.u.g)) fun j _ =>
      ⟨(one j).is.1, Submonoid.subset_closure ⟨_, ⟨j, rfl⟩, (one j).is.2.1⟩⟩) M).2 pos (l.trans_eq ?_)
    rw [map_nsmul, map_sum]; exact congrArg _ (Finset.sum_congr rfl fun j _ => (one j).poles.symm)
  refine .of_roots eq sub (charts · · |>.2.2) tiny close (fun c m => (flat (charts c m).2.1).imp fun _ => .imp_right fun k => (charts c m).1.dvd.trans k.1)
    (fun V _ a b => Set.forall_mem_range.2 fun j => inside V a b j _ (one j)) (Set.forall_mem_range.2 fun j => ?_) (flat le)
  refine hasRoots_form (F.cox H) (one j).is.1 (one j).is.2.1 fun k p => ⟨(f j k p).1, (is j k p).is.2.1.trans (congrArg _ (Subtype.ext ?_))⟩
  rw [Submodule.coe_smul, (is j k p).poles, (one j).poles]; ext; simp [mul_max_of_nonneg]

theorem Under.of_pencils (f : J → Frac (F.rich H)) (pencil : ∀ j, ∃ u ∈ Grand.Limit.units P, (∃ s, (f j).IsPencil u s) ∧ ∀ k : ℕ, ∃ x, IsMonomial F ((k : ℝ)⁻¹ • u) x)
    (eq : Y.D.h = X.D.h + g) (le : 0 ≤ g.1 ∧ ∃ M : ℕ, g.1 ≤ M • ∑ j, (f j).1.u.g.1) (sub : X.D.charts ⊆ 𝒰 ∧ Y.D.charts ⊆ 𝒰) (all : 𝒰 ⊆ .range (f · |>.1))
    (small : ∀ j, Dom (F.rich H) ((huge d)⁻¹ • Y.D.h) (f j).1.u.g) (tiny : w ∈ Set.Icc 0 (huge d)⁻¹)
    (close : ∀ (V : Values) {E}, X.D.Has E → Inv 𝒰 E → Y.D.Has E → |X.t V E - Y.t V E| ≤ w * size X.D.h E)
    (inside : ∀ (V : Values) {E : (F.axes H).Mod V.R}, Inv 𝒰 E → Y.D.Has E → Inv (.range (f · |>.1)) E) : Under w X Y ((F.cox H).form g) 𝒰 := by
  choose u unit is x roots using pencil
  choose s is using is
  refine .of_monomials (u := u) (x := x) (fun j k _ => roots j k) (fun j => Divisors.unit_mem (neg_mem (unit j))) (fun j => ?_) eq (by simpa only [fun j => (is j).poles] using! le) sub
    (fun c m => ?_) tiny close fun V E a b j q k => ?_
  · obtain ⟨z, e, -⟩ := (is j).zeros
    have m := sub_mem z.2 (f j).1.u.g.2
    rw [e, (is j).poles] at m
    exact ⟨posPart_sub_negPart (u j) ▸ m, e ▸ z.2⟩
  · obtain ⟨j, rfl⟩ := all m
    exact ⟨(is j).is.2.1, ⟨(is j).is.1, 1, by rw [one_smul, (is j).poles]; exact Finset.single_le_sum (f := (-u · ⊔ 0)) (fun _ _ => le_sup_right) (Finset.mem_univ j)⟩, small j⟩
  rw [show q.1.u = (f j).1.u from k.is.2.1.trans (.trans (congrArg _ (Subtype.ext (k.poles.trans (is j).poles.symm))) (is j).is.2.1.symm)]
  exact inside V a b _ ⟨j, rfl⟩

end FormsAsCovers.Summit.Far.Lift.Wider
