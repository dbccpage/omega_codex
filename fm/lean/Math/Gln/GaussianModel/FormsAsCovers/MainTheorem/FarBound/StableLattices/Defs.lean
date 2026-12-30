import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.GlobalWords
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.Limit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.SimpleWordCriterion

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Cone
open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Filter
open Boxes (Surface Cross Sheet Reference)
open scoped NNReal

variable {K F P Arr B J I E : Type} [OpField K] [OpField F] [Consts K F] [Grand.Variety.Serves K F] {S : Surface K F P} {r : ℕ} {D₀ : S.Excess} {Q : Set Site}

def steps (n : ℕ) : ℕ := (2 ^ (n / 40)) ^ 4

instance (n) : NeZero (steps n) := ⟨by simp [steps]⟩

variable (S r D₀) in
structure Stage : Type 1 where
  ρ : Reference S r D₀
  {s : P → ℝ}
  {ξ : F}
  M : ℕ
  𝔠 : Subring F
  Θ : ℕ → Degrees K F
  contracted : IsContracted 𝔠 M s ρ
  twists (w : ℕ) : AreTwists ρ.cross.degrees (Θ w) 𝔠 (w + 1)
  skoda : ∀ᶠ w in atTop, Generates (Θ w) ρ.cross ξ
  const (a : K) : emb K F a ∈ 𝔠
  width : ρ.cross.width ≤ M
  reached : Boxes.AreReached (fun _ => ρ) fun _ => ρ.cross

def AreSlow (T : ℕ → Stage S r D₀) : Prop := ∃ k, ∀ᶠ n in atTop, (T n).M ≤ n ^ k

namespace Stage
variable (T : Stage S r D₀)

abbrev cone (w : ℕ) := degrees (coarse T.ρ.cross.degrees (w + 1)) (T.Θ w)

structure Serves (low top : Letters Arr I E T.ρ.cross.degrees Q) (𝓓 : Set F) (q w : ℕ) : Prop where
  narrow : ∃ v, q ^ 20 * v ≤ w ∧ Extends T.ρ.cross.degrees low.ring top.ring T.𝔠 v
  dead : ∀ x ∈ 𝓓, ∀ B : Sheet S r D₀, ∀ k ≤ q ^ 6 * (w + 1), ∀ m ≤ q ^ 6 * (w + 1), T.ρ.cross.top B 0 ≤ (T.ρ.cross.bot B k m 0).comap (B.φ x)

theorem letters {L : Letters Arr I E T.ρ.cross.degrees Q} (h : ∀ a, L.arrow a ∈ L.ring ∨ L.arrow a ∈ T.𝔠) (w) : Contracted (T.Θ w) T.𝔠 (w + 1) L :=
  ⟨T.twists w, fun c _ m => by simpa [Nat.mul_succ] using T.ρ.cross.degrees.mul (T.ρ.cross.degrees.const (c * w) 1) m, h⟩

end Stage

variable (Arr B J I E Q) in
structure StableLatticeDatum (T : ℕ → Stage S r D₀) : Type 1 where
  (n w : ℕ)
  L : Letters Arr I E (T n).ρ.cross.degrees Q
  arrow (a : Arr) : L.arrow a ∈ L.ring ∨ L.arrow a ∈ (T n).𝔠
  R : Rule Arr B
  Y : Lat ((T n).cone w)
  wild : J → Module.End Y.V.R Y.N
  keeps (j : J) : wild j ∈ Y.base.ring
  comm (j : J) (y : Ser F) : Lies Qᶜ y → Commute (wild j) (Y.φ y)
  box : Graded S r D₀ Y.φ
  η : ℝ
  inside : Inside (steps n ^ 6) (steps n ^ 6 * (w + 1)) (T n).ρ.cross η Y box
  size : bulk w (steps n) box.sheet ≤ (T n).M

abbrev StableLatticeDatum.case {T : ℕ → Stage S r D₀} (x : StableLatticeDatum Arr B J I E Q T) : Case K (Ser F) Arr B J I E Q :=
  ⟨_, ((T x.n).letters x.arrow x.w).letters, x.R, x.Y, x.wild, x.keeps, x.comm⟩

open Grand.Limit (Divisors)

variable {P₁ P₂ ι κ : Type} [Divisors P₁] [Divisors P₂] [Nonempty P₁] [Fintype ι] [DecidableEq ι] [Fintype κ] {d d' : ℕ} [NeZero d'] {Y : Summit.Model P₁ d} {Y' : Summit.Model P₂ d'}
  {g : Line.Product ι Y Y'} {H : (Summit.convex P₁).Convex} {H' : (Summit.convex P₂).Convex} {T : ℕ → Stage S r D₀}

def StableLatticeDatum.IsPaired (x : StableLatticeDatum (Lift.Sym (Y'.self.all.rich H')) B J I E Q T) (fits : g.lines.Fits H H') (N M : ℕ) (a : ℕ → ℝ) (c ε : ℝ)
    (low : Letters (Lift.Sym (Y'.self.all.rich H')) I E (T x.n).ρ.cross.degrees Q) (near : κ → Lift.Worlds.Part (Y'.self.all.rich H')) (t : κ → B → ℤ) : Prop :=
  ∃ π : Line.Pairing κ I E N M fits (T x.n).ρ.cross.degrees Q a c ε, π.low = low ∧ π.near = near ∧ π.top = x.L ∧ Lift.Worlds.ruleOf π.far t = x.R ∧
    (∀ q, (π.ξ' q).1 ∈ (T x.n).𝔠) ∧ (T x.n).Serves low x.L π.𝓓 (steps x.n) x.w

end FormsAsCovers.Summit.Far.Cone
