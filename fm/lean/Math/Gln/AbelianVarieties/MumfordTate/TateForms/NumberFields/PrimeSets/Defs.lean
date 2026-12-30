import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.PlacesFrobenius.Defs

open Matrix Polynomial Filter Topology

noncomputable section
namespace MumfordTateTateForms.N
open MumfordTateTateForms.Q MumfordTateTateForms.T
open MumfordTateTateForms.V (UniversalCover₂)

open Classical in
def cnt (B : Set ℕ) (X : ℕ) : ℝ := ((Finset.range X).filter fun p => p.Prime ∧ p ∈ B).card
def Thin (B : Set ℕ) : Prop := Tendsto (fun X : ℕ => cnt B X / Nat.primeCounting X) atTop (𝓝 0)
def Fat (B : Set ℕ) : Prop := ∃ c > 0, ∀ᶠ X : ℕ in atTop, c * Nat.primeCounting X ≤ cnt B X
def tau (n : ℕ) : ℤ := (X * ∏ k ∈ Finset.range n, (1 - X ^ (k + 1)) ^ 24 : ℤ[X]).coeff n
def r12 (n : ℕ) : ℕ := Nat.card {x : Fin 12 → ℤ // ∑ i, x i ^ 2 = n}

structure Seeded (n : ℕ) where
  S : Finset ℂ
  S_mem : 0 ∈ S
  x : Pl S
  x_mem : ∃ a : ℤ, x.1 = a
  ρ : FundamentalGroup (Pl S) x →* GL (Fin n) ℤ
  qu : ∀ (κ : ℂ → UniversalCover₂ x) (r : ℝ), 0 < r → ((∃ s ∈ S, Lifts κ fun q => s + r * q) ∨ Lifts κ fun q => r / q) →
    ∀ g w, 0 < w.im → κ (w + 2 * Real.pi) = g • κ w → ∃ k, k ≠ 0 ∧ IsNilpotent ((ρ g).1 ^ k - 1)
  rad : ℝ
  κ : ℂ → UniversalCover₂ x
  lifts : 0 < rad ∧ Lifts κ fun q => rad * q
  δ : Fin n → ℤ
  fix : ∀ g w, 0 < w.im → κ (w + 2 * Real.pi) = g • κ w → (ρ g).1 *ᵥ δ = δ
  spans : Submodule.span ℤ (Set.range fun g => (ρ g).1 *ᵥ δ) = ⊤

variable {n : ℕ} (Δ : Seeded n)

open Classical in
structure Short (M e N b η : ℕ) (r : (ℂ ≃+* ℂ) →* GL (Fin n) (ZMod N)) where
  G : Subgroup (GL (Fin n) (ZMod N))
  [fin : Fintype G]
  ρ : FundamentalGroup (Pl Δ.S) Δ.x →* G
  ρ_eq : ∀ γ, (ρ γ).1.1 = md N (Δ.ρ γ).1
  r_mem : ∀ σ, r σ ∈ G
  h : G → G → UniversalCover₂ Δ.x → ℂ
  hol : ∀ k g, Hol (h k g)
  mon : ∀ k g γ y, h k g (γ • y) = h k (g * ρ γ) y
  gal : ∀ k g σ, σ (h k g (o Δ.x)) = h k (g * (⟨r σ, r_mem σ⟩ : G)⁻¹) (o Δ.x)
  le : ∀ k g y, ‖h k g y‖ ≤ Real.exp b * (1 + ‖y.1.1‖) ^ e
  int : ∀ k, ∃ Q : ℤ[X][X], Q.Monic ∧ ∀ g y, Q.eval₂ (aeval y.1.1).toRingHom (h k g y) = 0
  tr : ∀ (P : MvPolynomial G ℤ) (a : Fin n → ZMod N), ∃ (q : ℤ[X]) (s : ℕ → ℤ), q ≠ 0 ∧ ∀ w, 0 < w.im →
    At (.mk fun j => s j / M ^ j) (Δ.κ w).1.1
      (aeval (Δ.κ w).1.1 q * ∑ g : G with g.1.1 *ᵥ (fun i => (Δ.δ i : ZMod N)) = a, MvPolynomial.aeval (fun k => h k g (Δ.κ w)) P)
  rank : η * (Fintype.card G - (Matrix.of fun g k => h k g (o Δ.x)).rank) ≤ Fintype.card G

structure Datum (l d : ℕ) where
  M : ℕ
  e : ℕ
  C : ℕ
  M_ne : M ≠ 0
  r : (a : ℕ) → (ℂ ≃+* ℂ) →* GL (Fin n) (ZMod (l ^ a))
  short : ∀ a, Nonempty (Short Δ M e (l ^ a) ((a + 2) ^ C) a (r a))
  ι : Matrix (Fin n) (Fin d) ℤ
  split : ∃ π : Matrix (Fin d) (Fin n) ℤ, π * ι = 1
  F : (a : ℕ) → (ℂ ≃+* ℂ) → Matrix (Fin d) (Fin d) (ZMod (l ^ a))
  F_eq : ∀ a σ, (r a σ⁻¹).1 * ι.map (↑) = ι.map (↑) * F a σ
  compat : ∀ {a b : ℕ} (h : l ^ a ∣ l ^ b) σ, (F b σ).map (ZMod.castHom h _) = F a σ
  J : Matrix (Fin d) (Fin d) ℤ
  J_unit : IsCoprime J.det l
  form : ∀ a σ, ∃ c : ZMod (l ^ a), (F a σ)ᵀ * md _ J * F a σ = c • md _ J

namespace Datum
variable {Δ} {l d : ℕ} (D : Datum Δ l d)
def Tr (p : ℕ) (t : ℤ) : Prop := |t| ≤ p ^ D.C ∧ ∀ v σ, Over p v → Frob p v σ → ∀ a, (D.F a σ).trace = t
def MatrixPrimeClass (a : ℕ) (g : Matrix (Fin d) (Fin d) ℤ) : Set ℕ := {p | ∃ v σ, Over p v ∧ Frob p v σ ∧ D.F a σ = md _ g}
def Spread : Prop := ∀ δ > 0, ∃ b s : ℕ, ∀ a, ∃ c > 0, ∀ᶠ X : ℕ in atTop, ∀ B : Set ℕ, δ * Nat.primeCounting X ≤ cnt B X →
  ∃ g : Fin s → Matrix (Fin d) (Fin d) ℤ, (∀ k, c * Nat.primeCounting X ≤ cnt (B ∩ D.MatrixPrimeClass a (g k)) X) ∧
    ∀ y : Matrix (Fin d) (Fin d) (ZMod (l ^ a)) × ZMod (l ^ a),
      l ^ b • y ∈ Submodule.span (ZMod (l ^ a)) (Set.range fun k => (md _ (g k), (1 : ZMod (l ^ a))))
end Datum

end MumfordTateTateForms.N
