import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.SequenceCovers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.MultipleCoverTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.LatticeCornerComparison

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Long.Covers
open Filter Short Diagonal Double Diagonal.PartialClassEmbedding Diagonal.PartialClassEmbedding.Test
open Grand.Limit (Divisors IsConvex)
open scoped NNReal

variable {P ι κ : Type} [Divisors P] [Fintype ι] [DecidableEq ι] {d N N' o t j : ℕ} [NeZero d] {X : Summit.Model P d} {H Z W : P → ℝ} {K δ ε : ℝ} {E : Sequence X H Z W ∅ K} {m η size : ℝ≥0}
  (c : Covers N E o δ ε m η size) {i : ℕ}

abbrev native (i : ℕ) := Native.free (E.Y i) (c.pos i)

abbrev top (i t : ℕ) (D : Deg (E.h i)) : (c.native i).Sub := Free.rows (E.Y i) (c.pos i) ↑(D + (t : ℝ) • (convex P).polar (E.h i))

abbrev bot (i t : ℕ) (D : Deg (E.h i)) : (c.native i).Sub := c.rel i (D + (t : ℝ) • (convex P).polar (E.h i))

variable (E) in
def value (T : PartialClassEmbedding.Test (X.self.all.axes (E.h i))) (t : ℕ) : ℝ := ∑ a ∈ T.t.support, T.t a * (E.E i).obj.chi (a + (3 * d + t + 1 : ℝ) • (convex P).polar (E.h i))

variable {J : Finset ι} {s : ι → X.self.Ring} {G : Deg (E.h i)} {T : PartialClassEmbedding.Test (X.self.all.axes (E.h i))} {g : κ → Deg (E.h i)}

variable (J s G) in
abbrev repeated (t : ℕ) := Double.joint J (fun x => (c.native i).y (X.self.fn (s x))) G (c.top i t) (c.bot i t)

theorem multiple (mem : t ∈ Set.Icc 2 o) (bears : Bears ε E i G) (one : ∃ x ∈ J, s x = 1) (each : ∀ x, s x ∈ X.self.all.sec G ∧ ∀ u, u * s x = s x * u) (narrow : δ ∈ Set.Ioc 0 1)
    (few : J.card ≤ j) (far : more d (PartialClassEmbedding.Test.next d N') ≤ N) (plain : T.IsPlain ∧ T.γ = (convex P).polar _) (le : ∀ x, (4 ^ E.n i : ℝ) • W ≤ g x) :
    (power ι (c.native i)).Quotient T g N' δ (j * m) (Double.cost d N' j * η) (η + size) (along J <| c.top i t ·) (c.repeated J s G t) (value E T t) :=
  have q := c.quotient i t mem plain le
  (Repeats.of_central q.tame.choose_spec.1.toLattice bears.nonneg one (each · |>.1) (each · |>.2)).quotient plain.1 q (E.big i).nonneg (Set.Ioc_subset_Icc_self narrow) few far fun x l =>
    c.lasts i t mem bears (Divisors.smul_mem l.1 (E.h i).2) ((IsConvex.const_mul (c := N + 3 * d + 1 - x) (E.h i).2 (by linarith [l.2])).congr fun _ => sub_mul ..)

theorem top_earlier (k : ℕ) (D) : c.top i (t + k) (D - k • (convex P).polar _) = c.top i t D := congrArg (fun a : Deg _ => Free.rows _ _ a.1) (by module)

theorem repeated_earlier (k : ℕ) (D) : c.repeated J s G (t + k) (D - k • (convex P).polar _) = c.repeated J s G t D := by
  unfold repeated Double.joint; rw [c.top_earlier]; exact congrArg _ (congrArg _ (congrArg (c.rel i) (by module)))

end FormsAsCovers.Summit.Far.Long.Covers
