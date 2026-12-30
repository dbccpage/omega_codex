module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.JetSections.Jet

@[expose] public section

namespace AbcNumberFields.ThetaHeights.Section

open MvPolynomial

def CarryLaws : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (K : Type) [CommRing K] (a b c : K),
    carry p a b = carry p b a ∧
      carry p a b + carry p (a + b) c = carry p b c + carry p a (b + c) ∧
      carry p (c * a) (c * b) = c ^ p * carry p a b

def CarryDerivation : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (R K : Type) [CommRing R] [CommRing K] [Algebra R K]
    (D : Derivation R K K) (a b : K),
    D (carry p a b) = (a + b) ^ (p - 1) * D (a + b) - a ^ (p - 1) * D a - b ^ (p - 1) * D b

def JetRing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p] (ε : K),
    ∃ (V : Type) (_ : CommRing V) (first : V →+* K) (second : V → K),
      IsJet p first ε second ∧ Function.Bijective fun v => (first v, second v)

def JetRingOf : Prop := CarryLaws → JetRing

def JetSmooth : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (B A K : Type) [CommRing B] [CommRing A] [CommRing K] [CharP K p]
    [Algebra B A] [Algebra.FormallySmooth B A] (π : A →+* K) (ε : K) (δ : B → K),
    IsJet p (π.comp (algebraMap B A)) ε δ →
      ∃ δ' : A → K, IsJet p π ε δ' ∧ ∀ b, δ' (algebraMap B A b) = δ b

def JetSmoothOf : Prop := JetRing → JetSmooth

def TwistedKaehler : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (B A K : Type) [CommRing B] [CommRing A] [CommRing K] [CharP K p]
    [Algebra B A] (π : A →+* K) (h : A → K), IsJet p π 0 h → (∀ b, h (algebraMap B A b) = 0) →
      ∃ Λ : Ω[A⁄B] →+ K, (∀ a ω, Λ (a • ω) = π a ^ p * Λ ω) ∧
        ∀ a, Λ (KaehlerDifferential.D B A a) = h a

def DerivationIterate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R K : Type) [CommRing R] [CommRing K] [CharP K p] [Algebra R K]
    (D : Derivation R K K), ∃ E : Derivation R K K, ∀ z, E z = D^[p] z

def DerivationPowerIdentity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R K : Type) [CommRing R] [CommRing K] [CharP K p] [Algebra R K]
    (D : Derivation R K K) (v : K),
    D^[p - 1] (v ^ (p - 1) * D v) = v ^ (p - 1) * D^[p] v - D v ^ p

def DependentColumns : Prop :=
  ∀ (R S κ η : Type) [CommRing R] [IsDomain R] [CommRing S] [Fintype κ] [DecidableEq κ]
    (x : R →+* S) (v : η → κ → R) (j : η ↪ κ) (M : Matrix κ κ S),
    ¬ LinearIndependent R v → (∀ e i, M i (j e) = x (v e i)) → M.det = 0

def MinorNonzero : Prop :=
  ∀ (S κ L : Type) [Field S] [Fintype κ] [DecidableEq κ] [Finite L] (v : κ → L → S),
    LinearIndependent S v → ∃ γ : κ → L, (Matrix.of fun i j => v j (γ i)).det ≠ 0

def AffineDeterminant : Prop :=
  ∀ (R σ : Type) [CommRing R] (g r : ℕ)
    (M : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) (MvPolynomial σ R)),
    (∀ i a, (M i (.inl a)).totalDegree ≤ 1) → (∀ i b, (M i (.inr b)).totalDegree = 0) →
      M.det.totalDegree ≤ g

def EigenHomogeneous : Prop :=
  ∀ (k T : Type) [Field k] [CommRing T] [Algebra k T] (𝒜 : ℕ → Submodule k T) [GradedAlgebra 𝒜]
    (U : Set kˣ) (c : T) (e : ℤ), U.Infinite →
    (∀ t ∈ U, ∃ σ : T →ₐ[k] T, (∀ d, ∀ a ∈ 𝒜 d, σ a = (t : k) ^ d • a) ∧ σ c = (t : k) ^ e • c) →
      c = 0 ∨ ∃ d : ℕ, (d : ℤ) = e ∧ c ∈ 𝒜 d

def TranslationInvariance : Prop :=
  ∀ (k T σ : Type) [Field k] [CommRing T] [IsDomain T] [Algebra k T] (P : MvPolynomial σ T)
    (a : σ → T) (U : Set k), U.Infinite →
    (∀ z ∈ U, aeval (fun i => X i + C (z • a i)) P = P) →
      ∀ (S : Type) [CommRing S] (x : T →+* S) (t : σ → S) (z : S),
        eval₂ x (fun i => t i + z * x (a i)) P = eval₂ x t P

def AvoidHyperplanes : Prop :=
  ∀ (k Λ D : Type) [Field k] [Infinite k] [Fintype Λ] [Finite D] (S : D → Type)
    [∀ j, Field (S j)] [∀ j, Algebra k (S j)] (v : ∀ j, Λ → S j), (∀ j, v j ≠ 0) →
      ∃ c : Λ → k, ∀ j, ∑ l, c l • v j l ≠ 0

def WittJet : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] [CharP K p],
    IsJet p (WittVector.constantCoeff : WittVector p K →+* K) 1 fun w => w.coeff 1

end AbcNumberFields.ThetaHeights.Section
