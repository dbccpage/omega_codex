import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.WeightPieces

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound Transport GenericFibreTheory.Rational Set
open Grand.Limit (Divisors)

variable {P ι R : Type} [Divisors P] [Fintype ι] [DecidableEq ι] [Ring R] [BigLength R] {d T n : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  {W : WideMod Y H R} {Z : Shifts Y.C (ι → ℚ)} {U V δ g D : Deg H} {A : (ι → ℚ) → Subring.center Y.Fn} {u : AddChar ℚ (Subring.center Y.Fn)} {i : ι} {t : ℚ}
  {lo hi η ε : ℝ} {Δ : Set (Deg H)} {O : Spaces R}

variable (Z u U V) in
def IsCoord : Prop := ∀ ⦃A⦄ ⦃x y : ℝ⦄ ⦃g : Deg H⦄, (∀ v, A v = 0 ∨ ∃ q : ℚ, (q : ℝ) ∈ Icc x y ∧ A v = u q) → g = y • U - x • V → weights Z A ∈ Y.wideSec g

variable (Z u) in
def scalar : AddChar ℚ Y.flat.Fn := ((weights Z).comp (Pi.constRingHom ..)).toMonoidHom.compAddChar u

theorem scalar_eq (q) : scalar Z u q = weights Z fun _ => u q := rfl

theorem IsCoord.mem (h : IsCoord Z U V u) (q y : ℚ) (m : 0 ≤ q ∧ q ≤ y) (e : g = (y : ℝ) • U := by push_cast; module) : scalar Z u q ∈ Y.wideSec g :=
  h (x := 0) (y := y) (fun _ => .inr ⟨q, ⟨mod_cast m.1, mod_cast m.2⟩, rfl⟩) (by simp [e])

variable (u T i lo hi) in
def markAt (x : ℚ) (v : ι → ℚ) := mark u T i (lo + x) (hi + x) v * u (-x)

theorem markAt_eq {x v} (le : hi ≤ lo + T) (m : ℤ) (k : (v i + m * T : ℝ) ∈ Ico (lo + (x : ℚ)) (hi + x)) : markAt T u i lo hi x v = u (v i + m * T - x) := by
  rw [markAt, mark_eq (by linarith) k, ← AddChar.map_add_eq_mul, sub_eq_add_neg]

theorem IsCoord.markAt (h : IsCoord Z U V u) (x) (e : g = hi • U - lo • V) : weights Z (markAt T u i lo hi x) ∈ Y.wideSec g := h (fun v => by
  by_cases o : v ∈ periodicSlab T i (lo + x) (hi + x)
  · exact .inr ⟨v i + o.choose * T + -x, by push_cast; constructor <;> linarith [o.choose_spec.1, o.choose_spec.2], by
      rw [Line.markAt, mark, dite_eq_left o, ← AddChar.map_add_eq_mul]⟩
  · simp [Line.markAt, mark_zero o]) e

@[simp] theorem by_zero {a b} : by' W a b 0 = 0 := by simpa using by_sum W (a := a) (b := b) (J := Empty) (x := 0) nofun

variable (W U η Δ) in
structure Straight (x : ℚ → Y.flat.Fn) : Prop where
  nonneg : 0 ≤ η
  ker {a b : Deg H} {t : ℚ} {O : Spaces R} (g : O ⟶ W.obj a) : 0 < t → a ∈ Δ → b ∈ Δ → b - a = (t : ℝ) • U → g ≫ by' W a b 1 = 0 → g ≫ by' W a b (x t) = 0 → rank g ≤ η
  coker {a b : Deg H} {t : ℚ} {O : Spaces R} (q : W.obj b ⟶ O) : 0 < t → a ∈ Δ → b ∈ Δ → b - a = (t : ℝ) • U →
    rank q ≤ rank (by' W a b 1 ≫ q) + rank (by' W a b (x t) ≫ q) + η
  len {a b c : Deg H} {t : ℚ} : 0 < t → a ∈ Δ → b ∈ Δ → c ∈ Δ → b - a = (t : ℝ) • U → c - b = (t : ℝ) • U → 2 * len (W.obj b) ≤ len (W.obj a) + len (W.obj c) + η

theorem abs_len_le {O' : Spaces R} (φ : O ⟶ O') : |len O - len O'| ≤ isoError φ := by
  rw [isoError_eq_sub, abs_le]; constructor <;> linarith [rank_le_src φ, rank_le_tgt φ]

end FormsAsCovers.Summit.Far.Line
