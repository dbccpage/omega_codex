import Gln.ArtinConjecture.SolubleLayers.GaussianForms.GrassmannianForms
namespace ArtinSoluble.L.Purity₂.GluingLines
open Matrix Lin
variable {k σ ι m n V : Type} [Field k] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

def IsPolynomialOnLines [AddCommGroup V] [Module k V] (u : V → k) : Prop := ∀ a b, ∃ P : Polynomial k, ∀ t, u (a + t • b) = P.eval t

def IsMultiAffine₂ (D : (ι → k) → k) : Prop := ∀ t q u, D (t + Pi.single q u) = D t + u * (D (t + Pi.single q 1) - D t)

structure Merged (ζ : Matrix m n k → (ι → k) → k) : Prop where
  ma : ∀ W, IsMultiAffine₂ (ζ W)
  ne : ζ 0 0 ≠ 0
  pure : ∀ t, ζ 0 t ≠ 0 → ∃ G : Matrix n m k, ∀ W, ζ W t = ζ 0 t * (1 + W * G).det

variable (r : m → σ) (c : n → σ) (f : Matrix m n k → (ι → k) → k)

structure Mergeable : Prop where
  ma : ∀ w, Blk r c w → IsMultiAffine₂ (f w)
  ne : f 0 0 ≠ 0
  gauss : ∀ t, f 0 t ≠ 0 → ∃ G : Matrix n m k, ∀ w, Blk r c w → f w t = f 0 t * (1 + w * G).det
  double : ∀ s s', s ≠ s' → ∃ (w t : _) (φ φ' : Bool → m → k) (e e' : Bool → n → k), Blk r c w ∧
    (∀ l i, (r i ≠ s → φ l i = 0) ∧ (r i ≠ s' → φ' l i = 0)) ∧ (∀ l j, (c j ≠ s → e l j = 0) ∧ (c j ≠ s' → e' l j = 0)) ∧ f w t ≠ 0 ∧
    ∀ i l, f w t * f (w + vecMulVec (φ i) (e l) + vecMulVec (φ' l) (e' l)) t ≠
      f (w + vecMulVec (φ i) (e l)) t * f (w + vecMulVec (φ' l) (e' l)) t ↔ i = l

structure Auto where
  P : Matrix m m k
  Q : Matrix n n k
  τ : Equiv.Perm ι
  order : ∃ N, 0 < N ∧ P ^ N = 1 ∧ Q ^ N = 1
  blk : ∀ w : Matrix m n k, Blk r c w → Blk r c (P * w * Q)
  eq : ∀ (w : Matrix m n k) t, Blk r c w → f (P * w * Q) (t ∘ τ) = f w t

variable {r c f}

def Auto.fix (γ : Auto r c f) : Submodule k (Matrix m n k) where
  carrier := {w | Blk r c w ∧ γ.P * w * γ.Q = w}
  zero_mem' := ⟨fun _ _ _ => rfl, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, by rw [Matrix.mul_add, Matrix.add_mul, a.2, b.2]⟩
  smul_mem' x _ a := ⟨a.1.smul x, by rw [Matrix.mul_smul, Matrix.smul_mul, a.2]⟩

def Auto.Splits (γ : Auto r c f) (q : ι) : Prop :=
  ∃ (t y : ι → k) (a b : Bool → γ.fix → k), t ∘ γ.τ = t ∧ y ∘ γ.τ = y ∧ (∀ q', y q' ≠ 0 → γ.τ.SameCycle q q') ∧ f 0 t ≠ 0 ∧
    (∀ l, IsPolynomialOnLines (a l) ∧ IsPolynomialOnLines (b l) ∧ ∃ w w', a l w * b l w' ≠ a l w' * b l w) ∧
    ∀ u : k, ∃ H : γ.fix → k, IsPolynomialOnLines H ∧ ∀ w : γ.fix, f w (t + u • y) = (a true w + u * b true w) * (a false w + u * b false w) * H w

variable (r c f) in
def IsLift [Fintype ι] (G : Matrix (n ⊕ ι) (m ⊕ ι) k) : Prop :=
  ∀ w t, Blk r c w → f w t = f 0 0 * (1 + fromBlocks w 0 0 (diagonal t) * G).det

end ArtinSoluble.L.Purity₂.GluingLines
