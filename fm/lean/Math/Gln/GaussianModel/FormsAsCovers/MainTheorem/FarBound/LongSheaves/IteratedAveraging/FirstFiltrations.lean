import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.MultipleCovers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.FreeDoubledCover

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Long.Covers
open Filter Short Diagonal Double
open Grand.Limit (Divisors IsConvex)
open Subquotient₃ (Ahead)
open Wide (acting)
open scoped NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P α : Type} [Divisors P] [Fintype α] {d N N' o t i : ℕ} [NeZero d] {X : Summit.Model P d} {H Z W : P → ℝ} {K δ ε : ℝ} {E : Sequence X H Z W ∅ K} {m η size : ℝ≥0}
  (c : Covers N E o δ ε m η size) (mem : t ∈ Set.Icc 2 o) {A G a : Deg (E.h i)} {x : X.self.Ring}
include mem

theorem lattices : (c.native i).Lattice (c.top i t) ∧ (c.native i).Lattice (c.bot i t) :=
  let ⟨_, eq, plain⟩ := Slow.exists_plain X (E.big i).2
  let ⟨_, u, v⟩ := (c.quotient i t mem (g := Empty.elim) ⟨plain, eq⟩ nofun).tame; ⟨u.1, v.1⟩

theorem lasts_ahead (bears : Bears ε E i A) (k : Ahead (X.self.all.rich (E.h i)) N' a) (far : N' ≤ N) : Double.Lasts (c.top i t) (c.bot i t) A a η :=
  c.lasts i t mem bears k.1 (Boxes.isConvex_congr (Boxes.isConvex_add₂ (show IsConvex (N' • (E.h i).1 - a.1) from k.2) (Boxes.isConvex_smul (E.h i).2 (N + 3 * d + 1 - N') (sub_nonneg.2 (by norm_cast; omega))))
    (show _ = (N + 3 * d + 1 : ℝ) • (E.h i).1 - a.1 by module))

theorem lasts_repeated (scalar : x ∈ Wide.scalars X A) (one : Bears ε E i A) (two : Bears ε E i (G + A)) (up : 0 ≤ G.1) (k : Ahead (X.self.all.rich (E.h i)) N' a) (far : N' ≤ N) :
    Double.Lasts (A := power (Fin 4) (c.native i)) (along {0, 1} <| c.top i t ·) (c.repeated {0, 1} ![1, x, 0, x * 0] A t) G a (3 * η) :=
  have each (j : Fin 4) : ![1, x, 0, x * 0] j ∈ Wide.scalars X A := by fin_cases j <;> simp [scalar, Wide.one_scalars one.nonneg]
  Slow.lasts_joint (.of_central (c.lattices mem).1 one.nonneg ⟨0, by simp, rfl⟩ (each · |>.2) fun j => Subring.mem_center_iff.1 (each j).1) (c.lattices mem).1 (c.lattices mem).2 up
    (c.lasts_ahead mem one k far) (c.lasts_ahead mem two k far)

theorem kills_repeated (scalar : x ∈ Wide.scalars X A) (up : 0 ≤ A.1) (eq : G.1 = (4 ^ E.n i : ℝ) • W) (D) :
    along {0, 1} (c.top i t (D - G)) ≤ c.repeated {0, 1} ![1, x, 0, x * 0] A t D :=
  have each (j : Fin 4) : ![1, x, 0, x * 0] j ∈ Wide.scalars X A := by fin_cases j <;> simp [scalar, Wide.one_scalars up]
  let ⟨_, same, plain⟩ := Slow.exists_plain X (E.big i).2; have k := c.quotient i t mem (g := fun _ : Unit => G) ⟨plain, same⟩ fun _ => eq.ge
  le_inf (along_mono ((k.kills () D).trans (k.le D))) (((Repeats.of_central (J := {0, 1}) (c.lattices mem).1 up ⟨0, by simp, rfl⟩ (each · |>.2)
    fun j => Subring.mem_center_iff.1 (each j).1).total_le _).trans (Submodule.comap_mono ((congrArg (c.top i t) (sub_add_eq_add_sub ..)).trans_le (k.kills () _))))

theorem exists_first {T} {g : Deg (E.h i)} (scalars : Wide.AreScalars T g) {n : ℕ} (bears : Bears ε E i (n • g)) (pos : η ≠ 0) {a : α → Deg (E.h i)}
    (k : ∀ j, Ahead (X.self.all.rich (E.h i)) N' (a j)) (far : N' ≤ N) : ∃ x ∈ Wide.scalars X (n • g), ∀ j, ∃ Φ,
    letI Γ := along ({0, 1} : Finset (Fin 4)) (c.top i t (a j)); letI Z := c.repeated {0, 1} ![1, x, 0, x * 0] (n • g) t; letI R (r : ℕ) := Z (a j + n • g + r • g)
    Wide.IsLadder (acting (power (Fin 4) (c.native i))) T n Φ R ∧ Wide.Raises (acting (power (Fin 4) (c.native i))) T R ∧ (∀ r, (power (Fin 4) (c.native i)).Full (Φ r) ∧ Φ r ≤ Γ) ∧
      Z (a j) ≤ Φ 0 ⊓ R 0 ∧ R n ≤ Z (a j + (n • g + n • g)) ∧ 𝔤 Γ (Φ 0) ≤ ↑(3 * η) := by
  obtain ⟨top, bot⟩ := c.lattices (i := i) mem
  obtain ⟨x, scalar, main⟩ := Wide.exists_doubled top bot scalars n a (ENNReal.coe_ne_zero.2 pos)
  have each (j : Fin 4) : ![1, x, 0, x * 0] j ∈ Wide.scalars X (n • g) := by fin_cases j <;> simp [scalar, Wide.one_scalars bears.nonneg]
  have lattice := (Repeats.of_central (J := {0, 1}) top bears.nonneg ⟨0, by simp, rfl⟩ (each · |>.2) fun j => Subring.mem_center_iff.1 (each j).1).lattice top bot
  refine ⟨x, scalar, fun j => (main j).imp fun Φ ⟨ladder, inside, low, large⟩ => ⟨ladder, scalars.raises lattice _, inside,
    le_inf low (lattice.mono (by rw [zero_smul, add_zero]; exact le_add_of_nonneg_right bears.nonneg)), (congrArg _ (add_assoc ..)).le, large.trans ?_⟩⟩
  exact (add_le_add (mul_le_mul_right (c.lasts_ahead mem bears (k j) far) (2 : ENNReal)) le_rfl).trans_eq (by push_cast; ring)

end FormsAsCovers.Summit.Far.Long.Covers
