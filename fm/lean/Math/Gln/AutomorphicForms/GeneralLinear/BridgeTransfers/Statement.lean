import Gln.AutomorphicForms.GeneralLinear.BridgeRamanujan.Statement

open Filter Topology

noncomputable section
namespace GeneralLinearForms.AdelicTransferComparison
open GeneralLinearForms.RamanujanBridge

section
variable {C : Type} [Ops C]
def prod {r : Nat} (f : Fin r → C) : C := List.rec 1 (fun x _ y => x * y) (List.ofFn f)
structure IsHom {E E' : Type} [Ops E] [Ops E'] (σ : E → E') : Prop where
  map_one : σ 1 = 1
  map_add : ∀ x y, σ (x + y) = σ x + σ y
  map_mul : ∀ x y, σ (x * y) = σ x * σ y
variable [TopologicalSpace C]
def Nonneg (x : C) : Prop := x ∈ closure {x | ∃ M m, nat (M + 1) * x = nat m}
def Pos (x : C) : Prop := x ≠ 0 ∧ Nonneg x
structure IsPower (χ : C → C) : Prop where
  cont : ContinuousOn χ {t | Pos t}
  pos : ∀ t, Pos t → Pos (χ t)
  mul : ∀ t u, Pos t → Pos u → χ (t * u) = χ t * χ u
end

variable {E E' T T' : Type} [Ops E] [Ops E'] [Ops T] [Ops T'] [TopologicalSpace T] [TopologicalSpace T'] (C : Type) [Ops C] [TopologicalSpace C]
structure Form (ι : E → T) where
  n : Nat
  pos : 0 < n
  φ : Mat n T → C
  cusp : IsCusp ι φ
  cen : ∀ z z' : T, z * z' = 1 → ∃ c, ∀ g, RamanujanBridge.Inv g → φ (mul (diagonalMatrix fun _ => z) g) = c * φ g
structure IsobaricSum₄ (ι : E → T) where
  r : Nat
  f : Fin r → Form C ι
  χ : Fin r → C → C
  pow : ∀ i, IsPower (χ i)
variable {C}
def Form.Sat {ι : E → T} (f : Form C ι) (e : T) (q : Nat) (α : Fin f.n → C) : Prop := ∃ s, s * s = nat q ∧ Nonneg s ∧ IsSat e s f.φ α
def IsobaricSum₄.Sat {ι : E → T} (Y : IsobaricSum₄ C ι) (e : T) (q : Nat) (P : C → C) : Prop := ∃ β : ∀ i, Fin (Y.f i).n → C,
  (∀ i, (Y.f i).Sat e q (β i)) ∧ ∀ X, (prod fun i => prod fun j => X + -(β i j * Y.χ i (nat q))) = P X
variable (σ : E → E') (ι : E → T) (ε : T) (ι' : E' → T') (ε' : T')
def Above (e : T) (e' : T') : Prop := ∀ x, Small (e * ι x) → Small (e' * ι' (σ x))
variable (C)
def Products : Prop := ∀ f g : Form C ι, ∃ Y : IsobaricSum₄ C ι, ∀ e q α β, IsPlace e ε q → f.Sat e q α → g.Sat e q β →
  Y.Sat e q fun X => prod fun i => prod fun j => X + -(α i * β j)
def BaseChange : Prop := ∀ f : Form C ι, ∃ Y : IsobaricSum₄ C ι', ∀ e q e' m α, IsPlace e ε q → IsPlace e' ε' (Nat.pow q m) → Above σ ι ι' e e' → f.Sat e q α →
  Y.Sat e' (Nat.pow q m) fun X => prod fun i => X + -pow (α i) m
def Induction : Prop := ∀ f : Form C ι', ∃ (Y : IsobaricSum₄ C ι) (l : Nat) (s : Fin l → T), ∀ e q (r : Nat) (e' : Fin r → T') (m : Fin r → Nat) (β : Fin r → Fin f.n → C),
  IsPlace e ε q → (∀ i, e ≠ s i) → (∀ i, IsPlace (e' i) ε' (Nat.pow q (m i)) ∧ Above σ ι ι' e (e' i) ∧ f.Sat (e' i) (Nat.pow q (m i)) (β i)) →
  (∀ i j, e' i = e' j → i = j) → (∀ u p, IsPlace u ε' p → Above σ ι ι' e u → ∃ i, u = e' i) →
  Y.Sat e q fun X => prod fun i => prod fun j => pow X (m i) + -β i j

def Transfers : Prop := ∀ (C : Type) [Ops C] [TopologicalSpace C] (c : Fin 2 → C), IsComplex c →
  ∀ (E T : Type) [Ops E] [Ops T] [TopologicalSpace T] (d : Nat) (b : Fin d → E) (ι : E → T) (ε : T), IsAdeles b ι ε → Products C ι ε ∧
  ∀ (E' T' : Type) [Ops E'] [Ops T'] [TopologicalSpace T'] (d' : Nat) (b' : Fin d' → E') (ι' : E' → T') (ε' : T') (σ : E → E'), IsAdeles b' ι' ε' → IsHom σ →
    Induction C σ ι ε ι' ε' ∧ BaseChange C σ ι ε ι' ε'

end GeneralLinearForms.AdelicTransferComparison
