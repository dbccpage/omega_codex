import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.MiddleLevels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.GoodPrimeCuspForm

noncomputable section

namespace FormsAsCovers.Summit.Far.Short

open Filter Main Fibres Joint
open Summit.Boundary (IsSolid)
open Grand.Limit (Divisors IsConvex majorant)

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} (w : FactorWithLines C.pr C.total X) (mid : P → P) {u v : P → ℝ}

instance : Countable (Pick w) := Function.Injective.countable (f := (·.k.map Prod.snd)) fun ⟨a, x⟩ ⟨b, y⟩ e => by
  congr 1; rw [List.zip_of_prod x e, ← List.zip_of_prod y rfl]

theorem convex_pencils : IsConvex (pencils w) := Divisors.add_mem w.grid.first.convex ((convex P).Convex.sum_mem fun j _ => (w.grid.segment j).convex)

theorem pencils_nonneg : 0 ≤ pencils w := (w.grid.segment w.i).1.trans (Basic.le_pencils w w.i)

theorem negligible_poles : X.Negligible (pencils w) (C.T.poles ∘ w.σ) := .of_le (c := 1) (pencils_nonneg w) <| .of_nonneg <| by
  rw [one_smul, sub_nonneg, C.T.poles_eq_add]
  exact add_le_add_right (w.slow.ge.trans (Finset.single_le_sum (fun j _ => (w.grid.segment j).1) (Finset.mem_univ w.i))) (C.fast ∘ w.σ)

variable {w} in
theorem negligible_low : u ∈ X.lows (pencils w) → X.Negligible (pencils w) u := fun ⟨_, _, c, p, h⟩ => have z := pencils_nonneg w
  (h.covers.negligible (smul_nonneg p z)).trans (.of_le (c := c) z (.of_nonneg (sub_self _).ge)) (smul_nonneg p z) z

structure IsWhole : Prop extends IsMiddle w mid where
  idem (q : P) : mid (mid q) = mid q
  lifting : ∀ x ∈ w.l, Lifting C.total X fun q => (x.1 q).1
  sum : majorant ∘ mid = (w.l.map fun x q => majorant (x.1 q).1).sum
  theta : X.HasTheta (C.T.poles ∘ w.σ)

open Classical in
def factorBoundarySum (pr : P → Graph.Pair G.n) : P → ℝ := (w.l.map fun x => if (fun q => C.pr (x.1 q).1) = pr then fun q : P => majorant (x.1 q).1 else 0).sum

theorem _root_.FormsAsCovers.Summit.Boundary.IsSolid.add {B} {pr : P → Graph.Pair G.n} (h : IsSolid X B u pr) (k : IsSolid X B v pr) : IsSolid X B (u + v) pr := ⟨fun δ p => by
  obtain ⟨⟨_, φ, a, a₁, a₂, a₃, x⟩, _, ψ, b, b₁, b₂, b₃, y⟩ := And.intro (h.1 _ (half_pos p)) (k.1 _ (half_pos p))
  exact ⟨_, Fin.append φ ψ, a + b, add_mem a₁ b₁, add_nonneg a₂ b₂, a₃.add b₃, fun q => by
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.add_apply]; linarith only [x q, y q]⟩, h.2⟩

namespace IsWhole

variable {w mid} (h : IsWhole w mid)
include h

theorem hasTheta : X.HasTheta (pencils w) := h.theta.trans (negligible_poles w) (fun _ => C.T.poles_nonneg _) (pencils_nonneg w)

theorem lines : majorant - majorant ∘ mid ∈ X.lows (pencils w) :=
  eq_sub_of_add_eq' h.size ▸ list_sum_mem (List.forall_mem_map.2 fun _ m => (Basic.line w m).2)

theorem less (q) : majorant (mid q) ≤ majorant q := sub_nonneg.1 (h.lines.2.1 q)

theorem isSolid {x} (m : x ∈ w.l) : IsSolid X ⟨_, convex_pencils w⟩ (factorBoundarySum w fun q => C.pr (x.1 q).1) fun q => C.pr (x.1 q).1 := by
  have each {x} (m : x ∈ w.l) {u} (c : IsConvex u) := have z := C.T.poles_nonneg
    (Total.isSolid C.atlases.one (B := ⟨C.T.poles, (C.T.isShtukas C.atlases.one).convex_legs⟩)
      c z (.of_le (c := 1) z (.of_nonneg (by simp)))).pull (C := ⟨_, convex_pencils w⟩) (h.lifting x m).hom.some z (pencils_nonneg w)
      ((negligible_poles w).mono fun q => show C.T.poles _ ≤ C.T.poles _ by
        rw [C.T.poles_eq_add]; exact (congrArg (fun c => c.z + c.mirror.z) ((w.factors.each x m).2.2.2.1 q)).le)
  refine List.sum_induction (IsSolid X _ · _) (fun _ _ => .add) (each m .zero) (List.forall_mem_map.2 fun y i => ?_)
  split_ifs with e
  exacts [e ▸ each i Divisors.majorant_mem, each m .zero]

theorem covers {δ S} (k : Summit.Boundary.Covers X (pencils w) ((w.l.map fun x q => C.pr (x.1 q).1).map (factorBoundarySum w)).sum δ S) : Summit.Boundary.Covers X (pencils w) majorant δ S := by
  refine S.append_nil ▸ (k.add (u' := majorant - majorant ∘ mid) (δ' := 0) (L' := []) ⟨nofun, _, Tests.Space.mem_div (Y := convex P) h.lines.1, h.lines.2.1, negligible_low h.lines, by simp⟩).mono
    (sub_le_iff_le_add.1 ?_) (add_zero δ).le
  rw [sub_sub_cancel, h.sum, List.map_map]
  refine List.sum_le_sum fun x m => ?_
  rw [Function.comp_apply, factorBoundarySum]
  refine List.single_le_sum (List.forall_mem_map.2 fun _ _ => ?_) _ (List.mem_map.2 ⟨x, m, by simp⟩)
  split_ifs
  exacts [fun _ => (Divisors.majorant_pos _).le, le_rfl]

end IsWhole

omit [NeZero d] in
theorem theta_line (X : Summit.Model P d) (σ : P → C.T.P) (h : X.HasTheta (C.T.poles ∘ σ)) : X.line.HasTheta (C.T.poles ∘ fun q => σ q.1) :=
  Model.HasTheta.line (X := X) (Z := C.T.poles ∘ σ) (fun _ => C.T.poles_nonneg _) h

variable (C) [C.HasGrids]

theorem isWhole_shortWing (a) : IsWhole (C.shortWing a) (level id) := ⟨isMiddle_shortWing C a, fun _ => rfl, List.forall_mem_singleton.2 (.toLine _),
  funext fun _ => by simp [majorant_line], (Total.hasTheta C.atlases.one).line C.T.poles_nonneg⟩

theorem isWhole_level_level (a) : IsWhole (C.oneFactorWithLines a) (level (level id)) := ⟨isMiddle_level_level C a, fun _ => rfl, List.forall_mem_singleton.2 C.lifting_total,
  funext fun _ => by simp [majorant_line], theta_line C.total.line Prod.fst (isWhole_shortWing C a).theta⟩

theorem isWhole_shortWings (a) : IsWhole (C.shortWings a) (level (level (level id))) :=
  have h i := ((C.lifting_square i).andThen (.toLine _)).skip
  ⟨isMiddle_shortWings C a, fun _ => rfl, List.forall_mem_cons.2 ⟨h 0, List.forall_mem_singleton.2 (h 1)⟩, funext fun _ => by simp [majorant_line, Twin.majorant_eq],
    theta_line C.square.line.line (Twin.π 0 ·.1.1) (theta_line C.square.line (Twin.π 0 ·.1) (theta_line C.square (Twin.π 0) C.atlases.above.hasTheta))⟩

theorem isWhole_wings (a) : IsWhole (C.wings a) (level (level (level (level id)))) :=
  have h i := C.lifting_total.andThen (C.lifting_side i)
  ⟨isMiddle_wings C a, fun _ => rfl, List.forall_mem_cons.2 ⟨h 0, List.forall_mem_singleton.2 (h 1)⟩, funext fun _ => by simp [majorant_line, Twin.majorant_eq, Choices.side],
    theta_line C.three (Twin.π 0 ·.1.1.1) (isWhole_shortWings C a).theta⟩

end FormsAsCovers.Summit.Far.Short
