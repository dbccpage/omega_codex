import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Factors.Basic
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.UniformPolynomialNorms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.PointTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.PrimeAndHalfBalls

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Short
open Filter Topology Main Fibres Summit.Boundary Layers Joint
open Real (exp exp_pos)
open Grand (frank)
open Grand.Limit (Divisors IsConvex majorant)

variable {G : Given} {C : Choices G} {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} (w : FactorWithLines C.pr C.total X) (s : ℝ)
  (mid : P → P)

abbrev foot : P → Exact.Positions C.T.P C.k := Exact.place C.k (-s) ∘ w.σ

variable (C) in
abbrev graph (q : Exact.Positions C.T.P C.k) : ℂ := Exact.graphOf C.T.bases.K' (C.T.moved C.k q).det

abbrev baseUnits : Set (P → ℝ) := (· ∘ foot w s) '' .range fun g q => (C.T.moved C.k q).det.G g

def walls : List (P → ℝ) := w.l.map (C.classes.far.Z ∘ place s ·.1) ++ (units w s (spare w s)).map (·⁺)

structure Rig where
  b : Scales.Band P
  (B R : ℝ)
  source : Bool → Scales.Source d (frank G.n - 1) (C.T.moved C.k) (C.T.moved C.k · |>.chain.z) C.classes.V (graph C) B
  same (a) : (source a).ζ = C.classes.far.ζ a ∧ (source a).H = C.classes.far.H ∧ (source a).Z = C.classes.far.Z
  serves : ∀ x ∈ w.l, ∀ a, (source a).Serves b (fun q => (place s x.1 q).1) (exp s • fun q => (x.1 q).2) R
  eq : b.z = C.fast ∘ w.σ ∧ b.V = placeClassProfile w s ∧ b.graph = graph C ∘ foot w s
  low : X.IsLow (pencils w) b.a
  scaleBoundLe : Scales.pointNorm d ≤ b.B
  long : ∀ υ ∈ spare w s, υ ∈ Grand.Limit.units P ∧ IsConvex (b.Z - υ ⊔ 0)
  base : b.Z = (walls w s).sum
  above : IsConvex (b.U - b.Z) ∧ IsConvex (b.U - b.z)
  middle : ∀ x ∈ w.l, IsConvex (R • b.U - fun q => C.classes.far.H ((place s x.1 q).1, 0))
  fat : ∀ x ∈ w.l, ∀ c : ℕ, ∀ᶠ R : ℝ in atTop, IsConvex (R • b.U - (C.classes.far.H + C.classes.far.Z) ∘ Exact.thin c ∘ place s x.1)

structure Pick where
  k : List (((P → C.T.P × ℝ) × ℂ) × Bool)
  eq : k.map Prod.fst = w.l

variable {w s} in
def Rig.lineTestList (ρ : Rig w s) (c : Pick w) : List (Scales.LinePolynomialData d ρ.b) :=
  (spare w s).pmap (fun υ m => Scales.spare (ρ.long υ m).1 ρ.scaleBoundLe (ρ.long υ m).2) (fun _ => id) ++
    c.k.pmap (fun x (m : x.1 ∈ w.l) => (ρ.serves x.1 m x.2).factorPolynomialData) fun _ m => c.eq ▸ List.mem_map_of_mem m

structure IsMiddle : Prop where
  pulls : Exact.Pulls mid
  base (q) : w.σ (mid q) = w.σ q
  factor : ∀ x ∈ w.l, ∀ q, x.1 (mid q) = ((x.1 q).1, 0)
  spare : ∀ υ ∈ w.spare, ∀ q, υ (mid q) = 0
  size : majorant ∘ mid + ((w.l.map (fun x q => (x.1 q).2) ++ w.spare).map abs).sum = majorant

variable {w s} in
theorem Rig.fibre (ρ : Rig w s) : ρ.b.z = (C.T.moved C.k · |>.chain.z) ∘ foot w s :=
  ρ.eq.1.trans (funext fun q => (Infinity.Pole.legs_det (C.pr (w.σ q))).1.trans Exact.scale_z.symm)

variable {w s} in
inductive Rig.IsTrue (ρ : Rig w s) : Scales.Point ρ.b → Prop
  | ball {r l} (B : Scales.Ball ρ.b.z ρ.b.V ρ.b.graph (baseUnits w s) r l) (good : ρ.b.Good B.β r l) (holds) (width : r = exp (-l / 4)) (i)
    (core : B.core = (((lenses C.classes).balls l).ball i).core ∘ foot w s) (β : B.β = (((lenses C.classes).balls l).ball i).β) : IsTrue ρ (.ball B.core B.β good holds)
  | prime (x : Site C.classes) (concave finite) : IsTrue ρ (.finite (x.core ∘ foot w s) concave finite)

def error {b : Scales.Band P} (n : ℕ) : Scales.Point b → ℝ
  | .finite .. => 0
  | .ball (w := r) (l := l) .. => b.error n r l

def primeClassSize : ℝ := exp ((frank G.n - 1) / 2 * s) ^ w.l.length

variable (X) in
structure Sequence (H Z W : P → ℝ) (D : Set (P → ℝ)) (K : ℝ) where
  n : ℕ → ℕ
  h : ℕ → (convex P).Convex
  Y : ℕ → X.Over
  E (i : ℕ) : (Y i).Cx (h i)
  ω : ℝ → ℝ
  late (i) : i ≤ n i
  eq (i) : (h i).1 = H + (4 ^ n i : ℝ) • Z
  big (i) : X.IsBig (h i).1
  lim : Tendsto ω (𝓝[>] 0) (𝓝 0)
  fine (i) : Transport.IsFine (insert ((4 ^ n i : ℝ) • W) D) (K • (convex P).polar (h i)) (E i)
  modulus (i) : Transport.HasModulus ((convex P).polar (h i)) ω 1 (E i)

def Sequence.value {H Z W D K} (E : Sequence X H Z W D K) {b : Scales.Band P} (k : List (Scales.LinePolynomialData d b)) (o : ℝ) (i : ℕ) : ℝ :=
  (4 ^ E.n i) ^ k.length * Scales.global k (E.h i) fun g => (E.E i).obj.chi (g + o • (convex P).polar (E.h i))

variable (P) in
structure Budget where
  (K o : ℝ)
  (A c e : ℕ)
  U : (convex P).Convex

variable {w s} in
def Rig.Bounds (ρ : Rig w s) (mid : P → P) (β : Budget P) (c : Pick w) (W : P → ℝ) (D : Set (P → ℝ)) (a : ℝ) : Prop :=
  ∀ L : (convex P).Convex, ∃ L' : (convex P).Convex, ∃ B ∈ X.lows (pencils w), ∀ ν > (0 : ℝ), ∃ H Z : (convex P).Convex, L.1 ∈ Deg H ∧ X.IsBig H.1 ∧ 0 ≤ Z.1 ∧
    IsConvex ((β.A : ℝ) • (β.U.1 + (ρ.b.U + ρ.b.U ∘ mid)) + B + ν • L'.1 - H.1) ∧ IsConvex ((β.A : ℝ) • ρ.b.Z + ν • B - Z.1) ∧
      ∃ x > (0 : ℝ), ∀ E : Sequence X H.1 Z.1 (x • W⁺) D β.K, ∀ ε > 0, ∃ i, |E.value (ρ.lineTestList c) β.o i| ≤ a + ε

def HasSequences : Prop := ∃ β : Budget P,
  letI Holds (s : ℚ) (D : Set (P → ℝ)) (a : ℝ) := ∀ (ρ : Rig w s) (c : Pick w) ⦃x⦄, ρ.IsTrue x →
    ρ.Bounds mid β c (x.core ⊓ x.inner (ρ.lineTestList c)) D (β.c * (a + error (ρ.lineTestList c).length x))
  (∀ s, ∀ a > 0, Holds s {majorant ∘ mid} a) ∧ ∀ᶠ s : ℚ in atTop, Holds s ∅ (s ^ β.e * primeClassSize w s)

end FormsAsCovers.Summit.Far.Short
