import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SelfDualConverse.QuarticTwistFamilies
import Gln.AutomorphicForms.GeneralLinear.BridgeGalois.InfinitesimalCharacters
import Gln.Reciprocity.AllWeights.GaloisRepresentations.ElementaryDefinition.Defs

open Filter Topology

noncomputable section
namespace GeneralLinearForms.CompletedLFunctionComparison
open GeneralLinearForms.RamanujanBridge GeneralLinearForms.AdelicTransferComparison GeneralLinearForms.QuarticTwistFamilies Fn
open ReciprocityAllWeights.RankinSelbergTransfers (Integral Whole)

class Grp (Z : Type) extends Mul Z, One Z, Inv Z
class Sp (C : Type) where
  pi : C
  Γ : C → C
def Primes : Type := {p : Nat // QuarticTwistFamilies.Prime p}

section
variable {C : Type} [Ops C] {n : Nat}
def sm (f : Fin n → C) : C := sum (List.ofFn f)
def tr (g : Mat n C) : C := sm fun a => g a a
def Deg (P : C → Prop) (q : Nat) (σ : C → C) (m : Int) : Prop :=
  ∃ a b, m = Int.subNatNat a b ∧ ∀ x, Integral Whole x → P (pow (σ x) (Nat.pow q b) + -pow x (Nat.pow q a))
variable [Fn C]
def adj (g : Mat n C) : Mat n C := fun a b => cj (g b a)
def half (s : C) : C := s * inv (nat 2)
variable (C)
def IsQbar : Prop := ReciprocityAllWeights.RankinSelbergTransfers.IsClosure (fun x : C => x) ∧ ∀ x : C, ∃ M, Integral Whole (nat (M + 1) * x)
abbrev SU2 : Type := {c : Mat 2 C // mul (adj c) c = diagonalMatrix (fun _ => 1) ∧ det 2 c = 1}
abbrev Star : Type := {u : C // u ≠ 0}
abbrev Emb (E : Type) [Ops E] : Type := {τ : E → C // IsHom τ}
variable {C} [Sp C]
def GammaR (s : C) : C := pw Sp.pi (half (-s)) * Sp.Γ (half s)
variable [TopologicalSpace C]
structure IsComplexWithPiAndGamma (c : Fin 2 → C) : Prop extends IsFn c where
  pi : Pos (Sp.pi : C) ∧ lt (Sp.pi : C) (nat 4) ∧ Fn.exp (Sp.pi * Fn.i : C) = -1
  Γ : ∀ s : C, Tendsto (fun m : Nat => pw (nat m) s * (prod fun k : Fin m => nat (k.val + 1)) * Fn.inv (prod fun k : Fin (m + 1) => s + nat k.val)) atTop (𝓝 (Sp.Γ s))
def Completes {P : Type} (q : P → Nat) (b : P → FiniteList (C × Nat)) (μ T : FiniteList C) (N η : C) (Λ : C → C) : Prop :=
  (∀ k, im (T.z k) = 0) ∧ (∀ k, Nonneg (re (μ.z k))) ∧ Pos N ∧ nrm η = 1 ∧ Entire Λ ∧ (∀ s, Λ s = η * cj (Λ (1 + -cj s))) ∧ ∀ s, lt 1 (re s) →
    Eul q (fun _ => False) (fun v X => prod fun k => 1 + -(((b v).z k).1 * (X * pw (nat (q v)) (-half (nat ((b v).z k).2))))) s
      (Λ s * (prod fun k => inv (GammaR (s + μ.z k))) * inv (pw N (half s) * prod fun k => (s + -(T.z k * i)) * (s + -1 + -(T.z k * i))))
end

variable (C Ω Z : Type) [Ops C] [TopologicalSpace C] [Fn C] [Ops Ω] [Grp Z] [TopologicalSpace Z]
structure Datum : Type where
  mul_assoc : ∀ a b c : Z, a * b * c = a * (b * c)
  one_mul : ∀ a : Z, 1 * a = a
  inv_mul : ∀ a : Z, a⁻¹ * a = 1
  mul_cont : Continuous fun p : Z × Z => p.1 * p.2
  inv_cont : Continuous fun a : Z => a⁻¹
  gal : Z → Ω → Ω
  gal_one : ∀ a, gal 1 a = a
  gal_mul : ∀ g h a, gal (g * h) a = gal g (gal h a)
  onto : ∀ σ, IsHom σ ↔ ∃ g, σ = gal g
  isOpen : ∀ a, IsOpen {z | gal z a = a}
  P : Primes → Ω → Prop
  max : ∀ p, ReciprocityAllWeights.RankinSelbergTransfers.Over (fun x => x) (P p) (P p) ∧ P p (nat p.1)
  w : Primes → (Ω → Ω) → Z
  w_mul : ∀ p g h m n, Deg (P p) p.1 (gal g) m → Deg (P p) p.1 (gal h) n → w p (gal (g * h)) = w p (gal g) * w p (gal h)
  w_gal : ∀ p g n, Deg (P p) p.1 (gal g) n → gal (w p (gal g)) = gal g
  w_cont : ∀ p, ∀ U ∈ 𝓝 (1 : Z), ∃ A : FiniteList Ω, ∀ g, Deg (P p) p.1 (gal g) (Int.ofNat 0) → (∀ k, gal g (A.z k) = A.z k) → w p (gal g) ∈ U
  s : Primes → SU2 C → Z
  s_mul : ∀ p (a b c : SU2 C), c.1 = mul a.1 b.1 → s p c = s p a * s p b
  s_cont : ∀ p, Continuous (s p)
  s_gal : ∀ p c a, gal (s p c) a = a
  comm : ∀ p g n c, Deg (P p) p.1 (gal g) n → w p (gal g) * s p c = s p c * w p (gal g)
  e : Emb C Ω
  ι : Star C → Z
  ι_mul : ∀ a b c : Star C, c.1 = a.1 * b.1 → ι c = ι a * ι b
  ι_cont : Continuous ι
  ι_gal : ∀ u a, gal (ι u) a = a
  j : Z
  j_sq : ∀ u : Star C, u.1 = -1 → j * j = ι u
  j_conj : ∀ u u' : Star C, u'.1 = cj u.1 → j * ι u = ι u' * j
  j_gal : ∀ a, e.1 (gal j a) = cj (e.1 a)

variable {C Ω Z} {E T : Type} [Ops E] [Ops T] [TopologicalSpace T]
def Place (ε : T) : Type := {v : T × Nat // IsPlace v.1 ε v.2}
section
variable {ι : E → T} {ε : T} (Y : FiniteList (Form C ι))
def rank : Nat := List.rec 0 (fun x _ y => Nat.add x y) (List.ofFn fun k => (Y.z k).n)
def Union (p : ∀ f : Form C ι, (Fin f.n → C) → Prop) (a : FiniteList C) : Prop :=
  ∃ β : ∀ k, Fin (Y.z k).n → C, (∀ k, p (Y.z k) (β k)) ∧ ∀ X, (prod fun k => prod fun l => X + -β k l) = a.ch X
def Sat (v : Place ε) : FiniteList C → Prop := Union Y fun f => f.Sat v.1.1 v.1.2
variable (ε) in
def Inf (τ : Emb C E) : FiniteList C → Prop := Union Y fun f => InfinitesimalCharacterComparison.Inf ι ε i τ.1 f.φ
end

namespace Datum
variable (D : Datum C Ω Z) (ι : E → T) (ε : T) (κ : E → Ω) {n : Nat}
def H (z : Z) : Prop := ∀ a, D.gal z (κ a) = κ a
def loc (p : Primes) (x g y : Z) : Z := x⁻¹ * (D.w p (D.gal (x * g * x⁻¹)) * y) * x
variable {ε} in
def Weil (v : Place ε) (p : Primes) (x g : Z) (m : Nat) : Prop :=
  (∀ a, Integral Whole a → (Small (v.1.1 * ι a) ↔ D.P p (D.gal x (κ a)))) ∧ D.H κ g ∧ Deg (fun a => D.P p (D.gal x a)) v.1.2 (D.gal g) (Int.subNatNat 0 m)
variable (ρ : Z → Mat n C)
structure IsRep : Prop where
  one : ρ 1 = diagonalMatrix fun _ => 1
  mul : ∀ g h, D.H κ g → D.H κ h → ρ (g * h) = mul (ρ g) (ρ h)
  unitary : ∀ g, D.H κ g → RamanujanBridge.mul (adj (ρ g)) (ρ g) = diagonalMatrix fun _ => 1
  cont : ContinuousOn ρ {g | D.H κ g}
variable {ε} in
def Unr (v : Place ε) (a : FiniteList C) : Prop := ∀ p x g m c, D.Weil ι κ v p x g m → tr (ρ (D.loc p x g (D.s p c))) = sm fun k => pow (a.z k) m
def Attached (Y : FiniteList (Form C ι)) : Prop := D.IsRep κ ρ ∧ ForAllButFinitelyMany fun v : Place ε => ∃ a, Sat Y v a ∧ D.Unr ι κ ρ v a
variable {ε} in
def Factor (v : Place ε) (b : FiniteList (C × Nat)) : Prop := (∀ k, nrm (b.z k).1 = 1) ∧ ∀ p x (A : Mat n C), adj A = A → mul A A = A →
  (∀ X : Mat n C, mul A X = X ↔ ∀ g, D.Weil ι κ v p x g 0 → mul (ρ (D.loc p x g 1)) X = X) →
  ∀ g m (c : SU2 C) (t : C), D.Weil ι κ v p x g (m + 1) → c.1 = diagonalMatrix (fun a => if a.val = 0 then t else cj t) →
    tr (mul (ρ (D.loc p x g (D.s p c))) A) = sm fun k => pow (b.z k).1 (m + 1) * sm fun l : Fin ((b.z k).2 + 1) => pow t l.val * pow (cj t) ((b.z k).2 - l.val)
variable [Sp C]
def Signs (μ : FiniteList C) : Prop := ∀ (r : Nat) (x : Fin r → Z), (∀ k, D.H κ ((x k)⁻¹ * D.j * x k)) →
  (∀ y, D.H κ (y⁻¹ * D.j * y) → ∃ k, D.H κ ((x k)⁻¹ * y) ∧ ∀ l, D.H κ ((x l)⁻¹ * y) → l = k) → ∀ (u : Star C) (t : C), im t = 0 → nrm u.1 = exp t →
    (sm fun k => tr (ρ ((x k)⁻¹ * (D.j * D.ι u) * x k))) = sm fun k => exp ((Sp.pi * re (μ.z k) + nat 2 * t * im (μ.z k)) * i)

structure Laws : Prop where
  par : ∀ Y : FiniteList (Form C ι), (ForAllButFinitelyMany fun v : Place ε => ∃ a, Sat Y v a) → ∃ ρ : Z → Mat (rank Y) C, D.Attached ι ε κ ρ Y
  aut : ∀ n (ρ : Z → Mat n C), D.IsRep κ ρ → ∃ Y, D.Attached ι ε κ ρ Y
  unique : ∀ n n' (ρ : Z → Mat n C) (ρ' : Z → Mat n' C), D.IsRep κ ρ → D.IsRep κ ρ' → (ForAllButFinitelyMany fun v : Place ε => ∃ a, D.Unr ι κ ρ v a ∧ D.Unr ι κ ρ' v a) →
    ∀ g, D.H κ g → tr (ρ g) = tr (ρ' g)
  good : ∀ n (ρ : Z → Mat n C) Y, D.Attached ι ε κ ρ Y → ∀ (v : Place ε) a, Sat Y v a → D.Unr ι κ ρ v a
  inf : ∀ n (ρ : Z → Mat n C) Y (l : Emb C E → FiniteList C), D.Attached ι ε κ ρ Y → (∀ τ, Inf ε Y τ (l τ)) → ∀ x (τ : Emb C E) (u : Star C) ζ,
    (∀ a, τ.1 a = D.e.1 (D.gal x (κ a))) → u.1 = exp ζ → tr (ρ (x⁻¹ * D.ι u * x)) = sm fun k => exp ((l τ).z k * ζ + -(cj ((l τ).z k) * cj ζ))
  equation : ∀ n (ρ : Z → Mat n C), D.IsRep κ ρ → ∃ (b : Place ε → FiniteList (C × Nat)) (μ R : FiniteList C) (N η : C) (Λ : C → C),
    (∀ v, D.Factor ι κ ρ v (b v)) ∧ D.Signs κ ρ μ ∧ Completes (fun v => v.1.2) b μ R N η Λ ∧ ∀ s, Λ s = 0 → re s = half 1
  artin : ∀ n (ρ : Z → Mat n C) Y, D.Attached ι ε κ ρ Y → Y.n = 1 → (∀ τ, Inf ε Y τ ⟨n, fun _ => 0⟩) →
    ∃ A : FiniteList Ω, ∀ g, D.H κ g → (∀ k, D.gal g (A.z k) = A.z k) → ρ g = diagonalMatrix fun _ => 1
  sep : ∃ (f : Form C ι) (z : Emb C E → C), f.n = 1 ∧ InfinitesimalCharacterComparison.Unramified ε f ∧ Inj z ∧ ∀ τ, InfinitesimalCharacterComparison.Inf ι ε i τ.1 f.φ fun _ => z τ

def IsLanglands : Prop := ∀ (E T : Type) [Ops E] [Ops T] [TopologicalSpace T] (d : Nat) (b : Fin d → E) (ι : E → T) (ε : T) (κ : E → Ω),
  IsAdeles b ι ε → IsHom κ → D.Laws ι ε κ
end Datum

def Claim : Prop := ∃ (C Ω Z : Type) (_ : Ops C) (_ : TopologicalSpace C) (_ : Fn C) (_ : Sp C) (_ : Ops Ω) (_ : Grp Z) (_ : TopologicalSpace Z) (c : Fin 2 → C),
  IsComplexWithPiAndGamma c ∧ IsQbar Ω ∧ ∃ D : Datum C Ω Z, D.IsLanglands

end GeneralLinearForms.CompletedLFunctionComparison
