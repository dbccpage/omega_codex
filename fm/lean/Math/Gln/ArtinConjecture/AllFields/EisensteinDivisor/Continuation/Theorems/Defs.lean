import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Germ.RegularityDefs
namespace ArtinAllFields.EisensteinContinuation₃
open Matrix
variable {Λ D K U n : Type} [CommRing Λ] [CommRing D] [CommRing K] [Fintype n] [DecidableEq n]

def Versal (z : Λ →+* K) (der : U → Derivation ℤ Λ Λ) (B B' : Matrix n n Λ) : Prop :=
  ∀ C C' : Matrix n n K, C' * B.map z = 0 → B.map z * C' = 0 →
    C' * B'.map z + C * B.map z = 0 → B'.map z * C' + B.map z * C = 0 →
    (∀ a, trace (C * (B.map (der a)).map z + C' * (B'.map (der a)).map z) = 0) → C = 0 ∧ C' = 0

structure Eis (Λ U : Type) [CommRing Λ] where
  p : ℕ
  q : ℕ
  prime : p.Prime
  odd : p ≠ 2
  pow : ∃ e, q = p ^ (e + 1)
  L : Λ
  L' : Λ
  der : U → Derivation ℤ Λ Λ

namespace Eis
variable (S : Eis Λ U)

def dL (a : U) : Λ := S.der a S.L
def L₁ : Λ := S.L + S.q * S.L'

def J : Ideal Λ := Ideal.span {(S.p : Λ), S.L, S.L'}

def sing : Ideal Λ := S.J ⊔ ideal S.dL

structure Good (𝔤 : Ideal Λ) : Prop where
  prime : 𝔤.IsPrime
  le : S.J ≤ 𝔤
  indep : ∃ a b, S.dL a * S.der b S.L' - S.dL b * S.der a S.L' ∉ 𝔤

structure Presents (𝔶 : Ideal Λ) (B B' : Matrix n n Λ) : Prop where
  noeth : IsNoetherianRing Λ
  smooth : CoordAt 𝔶 ![(S.p : Λ)]
  le : S.J ≤ 𝔶
  det₂ : ∃ s ∉ 𝔶, ∃ s' ∉ 𝔶, s * B.det = s' * S.L
  det₁ : ∃ s ∉ 𝔶, ∃ s' ∉ 𝔶, s * (B + S.q • B').det = s' * S.L₁
  versal : Versal (Ideal.Quotient.mk 𝔶) S.der B B'
  corank : ∀ v : Fin 3 → n → Λ ⧸ 𝔶, (∀ i, B.map (Ideal.Quotient.mk 𝔶) *ᵥ v i = 0) →
    ¬ LinearIndependent (Λ ⧸ 𝔶) v

def Nodal (𝔶 : Ideal Λ) : Prop := ∃ (m : ℕ) (B B' : Matrix (Fin m) (Fin m) Λ), S.Presents 𝔶 B B'

structure Site (𝔶 : Ideal Λ) (ψ : Λ →+* D) : Prop where
  isPrime : 𝔶.IsPrime
  dom : IsDomain D
  prime : Prime (S.p : D)
  mapL : ψ S.L = 0
  mapL' : ψ S.L' = 0
  le : S.J ≤ 𝔶
  generic : ∀ x, (S.p : D) ∣ ψ x → MemAt 𝔶 S.J x

variable (𝔶 : Ideal Λ) (ψ : Λ →+* D)

def Sec (k : ℕ) (x : U → D) (f : D) : Prop :=
  ∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → ∀ a, S.dL a ∉ 𝔤 → ∃ s ∉ 𝔤, ∃ r, (S.p : D) ^ k ∣ ψ s * f - ψ r * x a

structure ModP (γ : U → D) : Prop where
  prop : ∀ a b, (S.p : D) ∣ γ a * ψ (S.dL b) - γ b * ψ (S.dL a)
  ne : ∃ a, ¬ (S.p : D) ∣ γ a

structure IsLaw (γ : U → D) : Prop extends S.ModP ψ γ where
  sec : ∀ k a, S.Sec 𝔶 ψ k γ (γ a)

def Iso (x x' : U → D) : Prop :=
  ∀ k : ℕ, ∃ c c' : D, ¬ (S.p : D) ∣ c ∧ ¬ (S.p : D) ∣ c' ∧ ∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → ∀ a, S.dL a ∉ 𝔤 →
    ∃ s ∉ 𝔤, ∃ s' ∉ 𝔤, (S.p : D) ^ k ∣ ψ s * c * x a - ψ s' * c' * x' a

structure PositiveFor (B B' : Matrix n n Λ) (γ : U → D) : Prop extends S.ModP ψ γ where
  presents : S.Presents 𝔶 B B'
  form : ∃ (b c : n → D) (P : U → Matrix n n Λ),
    B.map ψ *ᵥ b = 0 ∧ c ᵥ* (B + S.q • B').map ψ = 0 ∧
    (∀ a, ∃ s ∉ 𝔶, ψ s * γ a = c ⬝ᵥ ((P a).map ψ *ᵥ b)) ∧
    ∀ 𝔤 ≤ 𝔶, S.Good 𝔤 → ∃ a, trace (P a * B.adjugate) ∉ 𝔤

def Positive (γ : U → D) : Prop :=
  ∃ (m : ℕ) (B B' : Matrix (Fin m) (Fin m) Λ), S.PositiveFor 𝔶 ψ B B' γ

def Ample (γ : U → D) : Prop :=
  ∀ j k : ℕ, ∃ k' : ℕ, ∀ d f : D, ¬ (S.p : D) ∣ d → S.Sec 𝔶 ψ k' (fun a => d * γ a ^ j) f →
    ∃ s ∉ 𝔶, ∃ Q : MvPolynomial U Λ, Q.IsHomogeneous j ∧
      (S.p : D) ^ k ∣ ψ s * f - d * Q.eval₂ ψ γ

end Eis

def Close (p : ℕ) (𝔶 : Ideal Λ) (ψ : Λ →+* D) (γ γ' : U → D) : Prop :=
  ∀ k : ℕ, ∃ (s : U → Λ) (r : U → U →₀ Λ), (∀ a, s a ∉ 𝔶) ∧ ∀ a b, (p : D) ^ k ∣
    ψ (s a) * γ a * (ψ (s b) * γ' b + p * (r b).sum fun i x => ψ x * γ' i) -
    ψ (s b) * γ b * (ψ (s a) * γ' a + p * (r a).sum fun i x => ψ x * γ' i)

end ArtinAllFields.EisensteinContinuation₃
