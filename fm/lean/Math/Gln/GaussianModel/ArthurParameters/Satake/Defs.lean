import Gln.GaussianModel.ArthurParameters.DualGroup.TensorPower
import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.Product
import Gln.GaussianModel.ArthurParameters.Satake.WordLattice

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
open scoped Kronecker Topology
variable {ι m F M : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] {C : Cartan ι} [AddCommGroup F] [Module ℂ F] [AddCommGroup M] [Module ℂ M]

abbrev Loop (u w : List C.Node) := Matrix (Sub u × Sub w) (Sub u) (Frac ι)

abbrev IsLoop {u w : List C.Node} (d : ℤ) (φ : Loop u w) : Prop := IsHom (H u) ((H u).tensor (H w)) d φ

def Loop.cons {u w : List C.Node} (s : C.Node) (φ : Loop u w) : Loop (s :: u) w := .of fun y x =>
  if (Sub.cons.symm y.1).1 = (Sub.cons.symm x).1 then step s.aff (Sub.cons.symm x).1 • φ ((Sub.cons.symm y.1).2, y.2) (Sub.cons.symm x).2 else 0

variable (F M) in
structure Trace (q N : ℕ) (w : List C.Node) where
  B : C.Node → Module.End ℂ F
  tr (u : List C.Node) (d : ℤ) : Loop u w → F →ₗ[ℂ] M
  linear {u d φ ψ} (c : ℂ) : u.length ≤ N → IsLoop d φ → IsLoop d ψ → tr u d (c • φ + ψ) = c • tr u d φ + tr u d ψ
  cyclic {u u' i j ψ φ} : u.length ≤ N → u'.length ≤ N → IsHom (H u) (H u') i ψ → IsHom (H u') ((H u).tensor (H w)) j φ →
    tr u' (i + j) (ψ ⊗ₖ (1 : Mat w w) * φ) = (q : ℂ) ^ i • tr u (i + j) (φ * ψ)
  cons {u d} {φ : Loop u w} (s) : u.length < N → IsLoop d φ → tr (s :: u) d (φ.cons s) = tr u d φ ∘ₗ B s

@[simps] def fin : C.Weyl →* C.AffWeyl := ⟨⟨(⟨0, ·⟩), rfl⟩, fun _ _ => by ext1 <;> simp⟩

def reduced (w : C.Weyl) : List ι := Classical.epsilon fun l => (l.map C.s).prod = w ∧ l.length = (fin w).length

def around (B : C.Node → Module.End ℂ F) : Module.End ℂ F := ∑ w : C.Weyl, ((reduced w).map fun i => B (.inl i) - 1).prod

def periodic (q : ℕ) (s : C.Node) : Module.End ℂ (C.AffWeyl → ℂ) := .pi fun y =>
  if (y • s.aff).root.Pos then .proj y + (q : ℂ) • .proj (y * s.refl) else (q : ℂ) • .proj y + .proj (y * s.refl)

def shiftCharacter (q : ℕ) (g : ι → ℂˣ) (y : C.AffWeyl) : ℂ := ∏ i, (g i / q : ℂ) ^ y.shift i

structure IsForm (q : ℕ) (g : ι → ℂˣ) (B : C.Node → Module.End ℂ F) (f : F) : Prop where
  fixed (i) : B (.inl i) f = (1 + q : ℂ) • f
  eigen (u : List C.Node) : around B ((u.map B).prod f) = around (periodic q) ((u.map (periodic q)).prod (shiftCharacter q g)) (1 : C.AffWeyl) • f

def Kills (q : ℕ) (g : ι → ℂˣ) (w : List C.Node) (d : ℤ) (v : Sub w → Frac ι) : Prop :=
  ∃ N, ∀ᶠ g' in 𝓝 g, ∀ (F M : Type) [AddCommGroup F] [Module ℂ F] [AddCommGroup M] [Module ℂ M] (T : Trace F M q N w) (f),
    IsForm q g' T.B f → T.tr [] d (.of fun y _ => v y.2) f = 0

structure IsCyclic (q : ℕ) (t : ∀ u : List C.Node, ℤ → Mat u u → M) : Prop where
  linear {u d a b} (c : ℂ) : IsHom (H u) (H u) d a → IsHom (H u) (H u) d b → t u d (c • a + b) = c • t u d a + t u d b
  cyclic {u u' i j a b} : IsHom (H u) (H u') i a → IsHom (H u') (H u) j b → t u' (i + j) (a * b) = (q : ℂ) ^ i • t u (i + j) (b * a)

def HasCharacter (q : ℕ) {D : List C.Node} (x : Mat D D) (z : (ι → ℂˣ) → ℂ) : Prop :=
  ∃ c : List C.Node →₀ ℂ, (∀ (M : Type) [AddCommGroup M] [Module ℂ M] (t), IsCyclic (M := M) q t → t D 0 x = c.sum fun u r => r • t u 0 1) ∧
    ∀ (F : Type) [AddCommGroup F] [Module ℂ F] (B g) (f : F), IsForm q g B f → (c.sum fun u r => r • (u.reverse.map B).prod f) = z g • f

structure IsAmple (l : C.AffWeyl → Frac ι) : Prop where
  mul (x y) : l (x * y) = l x + x • l y
  node (s : C.Node) : ∃ c : ℝ, 0 < c ∧ l s.refl = (c : ℂ) • root s.aff

variable (C) in
def positive : Finset C.Root := {α | α.Pos}

variable (C) in
def Δ : Frac ι := ∏ α ∈ positive C, wt α.wt

variable (l : C.AffWeyl → Frac ι) {D : List C.Node} (x : Mat D D)

def moment (n : ℕ) : Frac ι := ∑ ε : Sub D, (sign ε.1 : Frac ι) * l (walk D ε.1) ^ n * x ε ε

structure IsPrimitive : Prop where
  hom : IsHom (H D) (H D) 0 x
  idem : x * x = x
  scalar {ψ} : IsHom (H D) (H D) 0 ψ → ∃ c : ℂ, x * ψ * x = c • x
  negative {ψ d} : IsHom (H D) (H D) d ψ → d < 0 → x * ψ * x = 0

def KilledBy (q : ℕ) (g : ι → ℂˣ) (k : ℕ) : Prop :=
  ∀ n ≥ k, ∀ w, w = D ++ D.reverse → Kills q g w (D.length + n) fun ε => l (walk D ε.1) ^ n * correspondenceCycle x w ε

structure Cuts (V : DualRep C m) (P : Matrix m m ℂ) : Prop extends IsPrimitive x where
  nodes (s) : s ∈ D
  real (g) : starRingEnd ℂ (V.torus g * P).trace = (V.torus (star g) * P).trace
  killed {q g k} : 1 < q → V.LengthLe P q g k → KilledBy l x q g (k + Fintype.card C.Weyl) ∧ KilledBy l (dual x) q g (k + Fintype.card C.Weyl)
  character {q : ℕ} : 1 < q → ∃ a b : ℝ, 0 < a ∧ q ^ D.length ≤ a * b ∧
    HasCharacter q x (fun g => a * (V.torus g * P).trace) ∧ HasCharacter q (dual x) fun g => b * (V.torus g⁻¹ * P).trace
  moment_lt : ∀ n < (positive C).card, moment l x n = 0 ∧ moment l (dual x) n = 0
  moment_eq : ∃ c : ℝ, c ≠ 0 ∧ moment l x (positive C).card = (c : ℂ) • Δ C ∧ moment l (dual x) (positive C).card = (c : ℂ) • Δ C

def IsCut (V : DualRep C m) (P : Matrix m m ℂ) : Prop := ∀ l, IsAmple l → ∃ (D : List C.Node) (x : Mat D D), Cuts l x V P

def IsTuned (V : DualRep C m) (P : Matrix m m ℂ) : Prop :=
  ∃ (m' : Type) (_ : Fintype m') (_ : DecidableEq m') (V' : DualRep (C.times C) m') (P' : _) (τ : ℝ → ι → ℂˣ) (t : ℝ → ℝ),
    IsCut V' P' ∧ Continuous τ ∧ (∀ r i, ‖(τ r i : ℂ)‖ = 1) ∧ Continuous t ∧ 0 < t 0 ∧ (∃ᶠ r in 𝓝 0, t r ≠ t 0) ∧
    (∀ g r, (V'.torus (Sum.elim g (τ r)) * P').trace = t r * (V.torus g * P).trace) ∧
    (∀ g r, (V'.torus (Sum.elim g (τ r))⁻¹ * P').trace = t r * (V.torus g⁻¹ * P).trace) ∧
    ∀ q g k, 1 < q → V.LengthLe P q g k → V'.LengthLe P' q (Sum.elim g (τ 0)) k

end ArthurParameters.Satake
