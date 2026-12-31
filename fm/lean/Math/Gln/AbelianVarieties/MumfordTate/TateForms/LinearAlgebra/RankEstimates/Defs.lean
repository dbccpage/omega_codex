import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimeSets.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.PuncturedPlane.FramesJetOperators

open Matrix Polynomial Fintype
open scoped Kronecker

noncomputable section
namespace MumfordTateTateForms.N
open MumfordTateTateForms.Q

section
variable {ι κ κ' β Qs k : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype β]
def n2 (v : ι → ℂ) : ℝ := ∑ a, ‖v a‖ ^ 2
def Rel (E h : ℝ) (t : Matrix κ ι ℂ) (t' : Matrix κ' ι ℂ) : Prop := ∃ V : Submodule ℂ (ι → ℂ),
  (card ι : ℝ) ≤ Module.finrank ℂ V + E ∧ ∀ v ∈ V, n2 (t *ᵥ v) ≤ Real.exp (2 * h) * n2 (t' *ᵥ v)
abbrev Up [DecidableEq ι] (E h : ℝ) (t : Matrix κ ι ℂ) : Prop := Rel E h t (1 : Matrix ι ι ℂ)
abbrev Lo [DecidableEq ι] (E h : ℝ) (t : Matrix κ ι ℂ) : Prop := Rel E h (1 : Matrix ι ι ℂ) t
def Sol [Field k] (E : ℝ) (P : Matrix κ β k) (T : Matrix β β k) (Q : Matrix β ι k) (θ : Matrix κ ι k) : Prop :=
  (card β : ℝ) ≤ T.rank + E ∧ ∃ W : Matrix β ι k, ((T * W - Q).rank : ℝ) ≤ E ∧ ((θ - P * W).rank : ℝ) ≤ E
open Classical in
def mx (k : Type) [Zero k] [One k] (e : ι → κ) : Matrix κ ι k := fun a b => if a = e b then 1 else 0
def Tri [Zero k] (d' : κ → ℕ) (d : ι → ℕ) (t t₀ : Matrix κ ι k) : Prop :=
  ∀ a b, (d' a < d b → t a b = 0) ∧ t₀ a b = if d' a = d b then t a b else 0
end

variable {n : ℕ} {Δ : Seeded n}
abbrev Seeded.G (Δ : Seeded n) := FundamentalGroup (Pl Δ.S) Δ.x
def Seeded.ell (Δ : Seeded n) (g : Δ.G) : ℝ := Real.log ((2 + ∑ i, ∑ k, (|(Δ.ρ g).1 i k| + |(Δ.ρ g⁻¹).1 i k|) : ℤ) : ℝ)

structure LevelFreeData (Δ : Seeded n) where
  C : ℕ
  K : ℕ
  nu : ℕ
  γ : Fin nu → Δ.G
  gen : Submodule.span ℤ (Set.range fun a => (Δ.ρ (γ a)).1 *ᵥ Δ.δ) = ⊤

namespace Short
variable {M e N b η : ℕ} {r : (ℂ ≃+* ℂ) →* GL (Fin n) (ZMod N)} (σ : Short Δ M e N b η r)
instance : Fintype σ.G := σ.fin
instance : DecidableEq σ.G := Classical.decEq _
def H : Matrix σ.G σ.G ℂ := .of fun g k => σ.h k g (o Δ.x)
def Φ (m : ℕ) : Matrix (σ.G × Fin m) (σ.G × Fin m) ℂ := toeplitzJetMatrix m (.of fun g k => tay (σ.h k g))
def lab (g : σ.G) : Fin n → ZMod N := g.1.1 *ᵥ fun i => (Δ.δ i : ZMod N)
end Short

section
variable {A β ι Qs : Type} [Fintype A] [Fintype β] [Fintype ι] [Fintype Qs] [DecidableEq Qs] {k : Type} [Field k]
def SolQ (f : GaussianInt →+* k) (E : ℝ) (P : Matrix ι β GaussianInt) (T : Matrix β β ℤ) (Q : A → Matrix β ι ℤ)
    (s : A → Equiv.Perm Qs) (θ : Matrix (ι × Qs) (ι × Qs) k) : Prop :=
  Sol E (P.map f ⊗ₖ (1 : Matrix Qs Qs k)) (T.map (↑) ⊗ₖ (1 : Matrix Qs Qs k)) (∑ a, (Q a).map (↑) ⊗ₖ mx k (s a)) θ
end

def Rng (C τ m u : ℕ) (b c : ℝ) : Prop := C ≤ τ ∧ τ ^ 2 ≤ m ∧ m ≤ u ∧ u ≤ τ * m ∧ b + Real.log c ≤ m

structure Ops (X : LevelFreeData Δ) {M e N b η : ℕ} [NeZero N] {r : (ℂ ≃+* ℂ) →* GL (Fin n) (ZMod N)} (σ : Short Δ M e N b η r) where
  P : Fin X.nu × Bool → ∀ m u : ℕ, Matrix (σ.G × Fin m) (σ.G × Fin (X.K * u)) GaussianInt
  T : ∀ u : ℕ, Matrix (σ.G × Fin (X.K * u)) (σ.G × Fin (X.K * u)) ℤ
  Q : ∀ m u : ℕ, (Fin n → ZMod N) → Matrix (σ.G × Fin (X.K * u)) (σ.G × Fin m) ℤ
  sc : ℕ → ℕ
  sc_ne : ∀ u, sc u ≠ 0
  Gx : Matrix σ.G σ.G ℤ
  Gx_eq : Gx.map (↑) = σ.Hᵀ * σ.H
  Fx : ℕ → Matrix σ.G σ.G ℤ
  Fx_eq : ∀ p, (Fx p).map (↑) = σ.Hᵀ * σ.H.map (· ^ p)
  T_le : ∀ u x y, |(T u x y : ℝ)| ≤ Real.exp (X.C * (b + e + Real.log (card σ.G) + 1))
  PQ_norm_le_exp : ∀ τ m u, Rng X.C τ m u (b + e * τ ^ 2) (card σ.G) → (∀ c x y, ‖GaussianInt.toComplex (P c m u x y)‖ ≤ Real.exp (X.C * u)) ∧
    ∀ a x y, |(Q m u a x y : ℝ)| ≤ Real.exp (X.C * u)
  frame : ∀ τ m, Rng X.C τ m m (b + e * τ ^ 2) (card σ.G) → Up 0 (X.C * m) (σ.Φ m) ∧ Up 0 (X.C * m) σ.H ∧ ∀ l : ℝ, 1 ≤ l →
    Lo (X.C * (1 / l + 1 / η) * card (σ.G × Fin m)) (l * m) (σ.Φ m) ∧ Lo (X.C * (1 / l + 1 / η) * card σ.G) (l * m) σ.H
  move : ∀ (τ m u : ℕ) (Qs : Type) [Fintype Qs] [DecidableEq Qs] (s : (Fin n → ZMod N) → Equiv.Perm Qs) c (E : ℝ)
    (Φ : Matrix ((σ.G × Fin m) × Qs) _ ℂ), Rng X.C τ m u (b + e * τ ^ 2) (card (σ.G × Qs)) → u = τ * m →
    E = X.C * (1 / √τ + τ / η) * card ((σ.G × Fin m) × Qs) → Φ = σ.Φ m ⊗ₖ (1 : Matrix Qs Qs ℂ) →
    ∃ θ, SolQ GaussianInt.toComplex E (P c m u) (T u) (Q m u) s ((sc u : ℂ) • θ) ∧
      Up E (X.C * u) θ ∧ Lo E (X.C * u) θ ∧
      (c.2 = false → Rel E (X.C * m - u) (Φ * θ - mx ℂ (fun x => (x.1, s (σ.lab (x.1.1 * σ.ρ (X.γ c.1))) x.2)) * Φ) Φ) ∧
      ∀ ϱ : ℝ, τ ≤ ϱ → ∃ B : Matrix ((σ.G × Fin m) × Qs) ((σ.G × Fin m) × Qs) ℂ, Rel E (-(ϱ * m)) (Φ * θ - B * Φ) Φ ∧ ∀ x y, B x y ≠ 0 → ∃ g g' : Δ.G,
        Δ.ell g ≤ X.C * τ * ϱ ∧ Δ.ell g' ≤ X.C * τ * ϱ ∧ x.1.1 = y.1.1 * σ.ρ g' ∧ x.2 = s (σ.lab (y.1.1 * σ.ρ g)) y.2
  bridge : ∀ (τ m u : ℕ) (ν : Type) [Fintype ν] [DecidableEq ν] (f : Fin m → ν → Fin u) (ϱ : ℝ)
    (Φ : Matrix ((σ.G × Fin m) × ν) _ ℂ), Rng X.C τ m u (b + e * τ ^ 2) (card σ.G) → card ν ≤ u →
    (∀ q, ∃ c : ℕ, ∀ i, (f i q : ℕ) = c + i) → τ ≤ ϱ → Φ = σ.Φ m ⊗ₖ (1 : Matrix ν ν ℂ) →
    ∃ B : Matrix (σ.G × Fin u) ((σ.G × Fin m) × ν) ℂ, Rel (X.C * (1 / τ + τ / η) * card ((σ.G × Fin m) × ν)) (-(ϱ * m))
      (σ.Φ u * mx ℂ (fun x : (σ.G × Fin m) × ν => (x.1.1, f x.1.2 x.2)) - B * Φ) Φ ∧
      ∀ x y, B x y ≠ 0 → ∃ g : Δ.G, Δ.ell g ≤ X.C * τ * ϱ ∧ x.1 = y.1.1 * σ.ρ g
  frob : ∀ (p : ℕ) (k : Type) [Field k] [CharP k p] (f : GaussianInt →+* k) (m u ϱ : ℕ), p.Prime → X.C < p → m ≤ u →
    card σ.G ≤ (Gx.map (Int.cast : ℤ → k)).rank + ϱ →
    ∃ (A : Matrix σ.G σ.G k) (Ψ : Matrix (σ.G × Fin (p * m)) ((σ.G × Fin m) × Fin p) k),
      (Gx.map (Int.cast : ℤ → k) * A - (Fx p).map (Int.cast : ℤ → k)).rank ≤ ϱ ∧
      Tri (fun x => x.2) (fun y => y.2 + p * y.1.2) Ψ (fun x y => if (x.2 : ℕ) = y.2 + p * y.1.2 then A x.1 y.1.1 else 0) ∧
      ∀ (Qs : Type) [Fintype Qs] [DecidableEq Qs] (s : (Fin n → ZMod N) → Equiv.Perm Qs) c (E : ℝ)
        (Ψ' : Matrix ((σ.G × Fin (p * m)) × Qs) (((σ.G × Fin m) × Qs) × Fin p) k),
        E = X.C * (ϱ * u + (e + 1) * card σ.G) * card Qs → (∀ x y, Ψ' x y = if x.2 = y.1.2 then Ψ x.1 (y.1.1, y.2) else 0) →
        ∃ θ θ', SolQ f E (P c m u) (T u) (Q m u) s θ ∧
          SolQ f (p * E) (P (c.1, xor c.2 (p % 4 = 3)) (p * m) (p * u)) (T (p * u)) (Q (p * m) (p * u)) s θ' ∧
          ((θ' * Ψ' - Ψ' * (θ ⊗ₖ (1 : Matrix (Fin p) (Fin p) k))).rank : ℝ) ≤ p * E

def OperatorProperty : Prop := ∀ (n : ℕ) (Δ : Seeded n) (M : ℕ), M ≠ 0 → ∃ X : LevelFreeData Δ, ∀ (e N b η : ℕ) [NeZero N]
  (r : (ℂ ≃+* ℂ) →* GL (Fin n) (ZMod N)) (σ : Short Δ M e N b η r), 0 < η → Nonempty (Ops X σ)

end MumfordTateTateForms.N
