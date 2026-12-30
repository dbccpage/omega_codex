import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Defs
namespace ArtinSoluble.L.Purity₂
open PreBlocks
variable {k Γ : Type} [Field k] [Group Γ] {B : Blocks k Γ}

structure PreBlocks.Stable (B : PreBlocks k Γ) (N : Subgroup Γ) (G : B.Mat) : Prop where
  tr : ∀ (g : Γ) s, ∀ e ∈ B.cols, ∀ φ, Inv N e → Inv N φ → G (g • s) (tr g e) (tr g φ) = G s e φ
  loc : ∀ s, ∀ e ∈ B.cols, ∀ φ, Inv N e → Inv N φ → B.VanishesOutsideSlots {s}ᶜ e → G s e φ = 0

def PreBlocks.Symmetric (B : PreBlocks k Γ) (N : Subgroup Γ) (T : Set B.S) (G : B.Mat) : Prop :=
  Inv N G ∧ ∀ g : Γ, ∃ c : B.S → kˣ, Inv N c ∧ ∀ s ∈ T, ∀ s' ∈ T, ∀ e φ, B.IsCol N 1 s e → B.IsRow N 1 s' φ →
    G (g • s) (tr g e) (tr g φ) = (c s / c s' : k) * G s e φ

def PreBlocks.SimpleZero (B : PreBlocks k Γ) (T : Set B.S) (f F : B.Pt → k) (x : B.Pt) : Prop :=
  Inv (⊤ : Subgroup Γ) x ∧ f x = 0 ∧
    ∃ (y : B.Pt) (P : Polynomial k), Inv (⊤ : Subgroup Γ) y ∧ B.VanishesOutsideSlots T y ∧ P.coeff 1 ≠ 0 ∧ ∀ u, F (x + u • y) = P.eval u

variable (B) in
structure Lines where
  Q : Set B.S
  smul_mem : ∀ g : Γ, ∀ s ∈ Q, g • s ∈ Q
  v : B.V
  row : ∀ r r', B.slot r ∈ Q → B.slot r = B.slot r' → r = r'
  col : ∀ e ∈ B.cols, ∀ r, B.slot r ∈ Q → ∃ c : k, e r = c • v
  mem : (fun r => Q.indicator (1 : B.S → k) (B.slot r) • v) ∈ B.cols

namespace Lines
variable (Λ : Lines B)

noncomputable def slope (t : B.S → k) : B.Pt := fun r => Λ.Q.indicator t (B.slot r) • Λ.v

noncomputable def unit (L : Subgroup Γ) (s : B.S) : B.Pt := Λ.slope ((orb L s).indicator 1)

def FullRank (f : B.Pt → k) : Prop :=
  ∃ (x : Bool → B.Pt) (r n : ℕ) (ρ : Fin r → B.X) (w : Fin n → B.S), (∀ b, Inv (⊤ : Subgroup Γ) (x b) ∧ f (x b) ≠ 0) ∧
    (∀ a, x true a ≠ x false a → ∃ i, a ∈ orb (⊤ : Subgroup Γ) (ρ i)) ∧ (∀ s ∉ Λ.Q, ∃ i, s ∈ orb (⊤ : Subgroup Γ) (B.slot (ρ i))) ∧
    (∀ i, w i ∈ Λ.Q) ∧ ∀ G : Bool → Matrix (Fin n) (Fin n) k,
      (∀ b (t : Fin n → k), f (x b + ∑ i, t i • Λ.unit ⊤ (w i)) = f (x b) * (1 + Matrix.diagonal t * G b).det) → r ≤ (G true - G false).rank

def Free (N A : Subgroup Γ) (F : B.Pt → k) (s : B.S) : Prop :=
  ∃ (x : Bool → B.Pt) (P : Bool → Polynomial k), (∀ b, Inv A (x b)) ∧ B.VanishesOutsideSlots Λ.Qᶜ (x true - x false) ∧
    (∀ b u, F (x b + u • Λ.unit A s) = (P b).eval u) ∧ IsCoprime (P true) (P false) ∧
    (P true).natDegree = (N ⊔ A ⊓ MulAction.stabilizer Γ s).relIndex A

structure Aux (p : ℕ) (N M A : Subgroup Γ) : Prop where
  prime : p.Prime
  normalM : M.Normal
  le : N ≤ M
  leA : M ≤ A
  reach : Reach ⊤ A
  pgroup : ∃ n, N.relIndex A = p ^ n
  sep : ∀ s ∈ Λ.Q, ∀ s' ∈ Λ.Q, (∀ g ∈ A, g • s ∈ orb N s ↔ g • s' ∈ orb N s') → s' ∈ orb A s
  index : N.relIndex M = p
  nonSplit : ∀ s ∉ Λ.Q, NonSplit N M s

structure Visible (N A : Subgroup Γ) (f F : B.Pt → k) : Prop where
  two : ∃ s ∈ Λ.Q, ∃ s' ∈ Λ.Q, s' ∉ orb (⊤ : Subgroup Γ) s
  simple : ∃ x, B.SimpleZero Λ.Q f F x
  free : ∀ s ∈ Λ.Q, Λ.Free N A F s
  coupled : ∀ s ∈ Λ.Q, ∀ s' ∈ Λ.Q, B.Coupled ⊤ f s s'
  rank : Λ.FullRank f

end Lines
end ArtinSoluble.L.Purity₂
