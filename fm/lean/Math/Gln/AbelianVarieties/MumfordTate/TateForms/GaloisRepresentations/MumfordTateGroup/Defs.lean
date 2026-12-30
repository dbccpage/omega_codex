import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AuxiliaryFunctions.Defs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {K : IntermediateField ℚ ℂ} {J : Type} [Fintype J] [DecidableEq J]
def Opn (F : IntermediateField ℚ ℂ) (γ : ℂ ≃ₐ[K] ℂ) : Prop := ∀ z ∈ F, γ z = z
def Lim (X : GalRep K n) (l : ℕ) [Fact l.Prime] (γ : ℂ ≃ₐ[K] ℂ) (R : Mat ℚ_[l] n) : Prop :=
  ∃ R₀ : Mat ℤ_[l] n, R₀.map (↑) = R ∧ ∀ ν, R₀.map (PadicInt.toZModPow ν) = X.r (l ^ ν) γ
noncomputable def chi (l : ℕ) [Fact l.Prime] (γ : ℂ ≃ₐ[K] ℂ) : ℚ_[l] :=
  ((cyclotomicCharacter ℂ l γ.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l])
def EigOn (X : GalRep K n) (l : ℕ) [Fact l.Prime] (F : IntermediateField ℚ ℂ)
    (c : (ℂ ≃ₐ[K] ℂ) → ℚ_[l]) (e : Ten ℚ_[l] J n) : Prop :=
  ∀ γ, Opn F γ → ∀ R, Lim X l γ R → ev e R = c γ • e
def IsTateTensorAt (X : GalRep K n) (l : ℕ) [Fact l.Prime] (j : ℕ) (e : Ten ℚ_[l] J n) : Prop :=
  ∃ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F ∧ EigOn X l F (fun γ => chi l γ ^ j) e
def Hdg (ξ : Mat ℝ n) (J : Type) [Fintype J] [DecidableEq J] : Submodule ℚ (Ten ℚ J n) :=
  Submodule.span ℚ {w | der ξ (fun i => (w i : ℝ)) = 0}
def CoreGen : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K], I ∈ K → ∀ (n : ℕ) (X : GalRep K n) (l l' : ℕ),
    l.Prime → l'.Prime → TorsionData X l l' → ∀ (m s : ℕ) (Ψ : Ten ℤ (Fin m) n), (∃ v, Ψ ⬝ᵥ v = 1) →
    (∀ N, N ≠ 0 → ∀ γ, ev (fun i => (Ψ i : ZMod N)) (X.r N γ)ᵀ = X.χ N γ ^ s • fun i => (Ψ i : ZMod N)) →
    ∀ (b : ℕ) (δ : ℝ), 0 < δ → ∃ a₀ : ℕ, ∀ a ≥ a₀, ∀ e : Ten ℤ (Fin m) n,
      (∀ γ, FixMod X (l ^ a * l' ^ b) γ s e) →
      (∀ i, |(e i : ℝ)| ≤ ((l ^ a * l' ^ b : ℕ) : ℝ) ^ (1 - δ)) →
      ∀ γ, FixMod X (l ^ a * l' ^ b * l') γ s e
def RatAll (X : GalRep K n) : Prop :=
  ∀ m j : ℕ, ∃ W : Submodule ℚ (Ten ℚ (Fin m) n), TateAll X j W ∧
    ∀ (l : ℕ) [Fact l.Prime] e, IsTateTensorAt X l j e ↔ e ∈ bc ℚ_[l] W
def TensorAll (X : GalRep K n) (ξ : Mat ℝ n) : Prop :=
  ∀ (m j l : ℕ) [Fact l.Prime] (e : Ten ℚ_[l] (Fin m) n),
    IsTateTensorAt X l j e ↔ e = 0 ∨ m = 2 * j ∧ e ∈ bc ℚ_[l] (Hdg ξ (Fin m))
def Line {S : Type} [Field S] [CharZero S] (P : Set (Mat S n)) (ξ : Mat ℝ n) : Prop :=
  ∀ (T : Type) [Fintype T] (d : T → ℕ) (e : ∀ t, Ten S (Fin (d t)) n),
    (∀ R ∈ P, ∃ c : S, ∀ t, ev (e t) R = c • e t) →
    (∃ d₀, ∀ t, e t = 0 ∨ d t = d₀) ∧ ∃ M : Set (Mat ℚ n), ξ ∈ Submodule.span ℝ (qr '' M) ∧
      ∀ X ∈ M, ∃ c : S, ∀ t, der (X.map (↑)) (e t) = c • e t
def MumfordTateMonoid (ξ : Mat ℝ n) : Submonoid (Mat ℂ n) := Submonoid.closure
  {T | ∃ (σ : ℂ ≃+* ℂ) (a b : ℝ), (a, b) ≠ 0 ∧ T = (cx (a • 1 + b • ξ)).map σ}
def MumfordTateVanishingIdeal (ξ : Mat ℝ n) : Set (MvPolynomial (Fin n × Fin n) ℚ) :=
  {p | ∀ T ∈ MumfordTateMonoid ξ, MvPolynomial.aeval (fun s => T s.1 s.2) p = 0}


def HodgeTateValue (z : Pt g) : Prop := ∀ (J : Type) [Fintype J] [DecidableEq J] (l : ℕ) [Fact l.Prime]
    (ι : Qb →+* PadicAlgCl l) (F : IntermediateField ℚ ℂ), FiniteDimensional ℚ F →
    ∀ c (e : Ten ℚ_[l] J (g + g)), e ≠ 0 → EigOn z.X l F c e →
      ∃ (j : ℕ) (F' : IntermediateField ℚ ℂ), FiniteDimensional ℚ F' ∧
        ∀ γ, Opn F' γ → Inert ι γ.toRingEquiv → c γ = chi l γ ^ j

def HasConj (z : Pt g) : Prop := ∀ τ : ℂ ≃+* ℂ, ∃ z' : Pt g, ∀ (l : ℕ) [Fact l.Prime],
    ∃ ρ : Mat ℚ_[l] (g + g), IsUnit ρ ∧ ∀ γ' : ℂ ≃ₐ[z'.K] ℂ, ∃ γ : ℂ ≃ₐ[z.K] ℂ,
      (∀ x, τ (γ x) = γ' (τ x)) ∧ ∀ R R', Lim z.X l γ R → Lim z'.X l γ' R' → R' * ρ = ρ * R

end MumfordTateTateForms
