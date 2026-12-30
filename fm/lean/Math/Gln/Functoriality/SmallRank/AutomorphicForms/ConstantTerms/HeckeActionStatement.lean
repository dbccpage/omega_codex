import Gln.Functoriality.SmallRank.Analysis.ExponentialPolynomials.Statement

namespace CellEstimates.MirabolicSeriesAndConstantTerms
open MeasureTheory CellEstimates.ExpPolynomialsAndLatticeHeights

noncomputable def act {r : ℕ} {B : Type} [AddCommGroup B] [Module ℂ B] (ℓ : Fin r → ℝ)
    (φ : AddMonoidAlgebra ℂ (Fin r → ℤ)) (H : (Fin r → ℝ) → B) : (Fin r → ℝ) → B :=
  fun z => φ.coeff.sum fun k c => c • H (z + fun i => k i * ℓ i)

structure Hecke (r : ℕ) where
  Hp : Type
  HL : Type
  [cp : CommRing Hp]
  [cL : CommRing HL]
  S : Hp →+* HL
  fin : S.Finite
  θ : HL →+* AddMonoidAlgebra ℂ (Fin r → ℤ)
  lam : Hp →+* ℂ
  central : ∀ i, ∃ (n : ℕ) (x : HL) (c : ℂ), 0 < n ∧ c ≠ 0 ∧
    θ x = AddMonoidAlgebra.single (Pi.single i (n : ℤ)) c

def Hecke.Eigen {r : ℕ} (𝒟 : Hecke r) {B : Type} [AddCommGroup B] [Module ℂ B] (ℓ : Fin r → ℝ)
    (H : (Fin r → ℝ) → B) : Prop :=
  letI := 𝒟.cp; letI := 𝒟.cL
  ∀ f, act ℓ (𝒟.θ (𝒟.S f)) H = 𝒟.lam f • H

def Kills {r : ℕ} {B : Type} [AddCommGroup B] [Module ℂ B] (Q : Polynomial ℂ) (i : Fin r) (α : ℝ)
    (H : (Fin r → ℝ) → B) : Prop := ∀ z, polyShift Q α (fun x => H (Function.update z i x)) = 0

def HeckeAnnihilatingPolynomial : Prop :=
  ∀ (r : ℕ) (𝒟 : Hecke r) (i : Fin r), ∃ Q : Polynomial ℂ, Q.eval 0 ≠ 0 ∧
    ∀ (ℓ : Fin r → ℝ) (B : Type) [AddCommGroup B] [Module ℂ B] (H : (Fin r → ℝ) → B),
      𝒟.Eigen ℓ H → Kills Q i (ℓ i) H

def ThetaRing : Prop :=
  ∀ (r : ℕ) (HL : Type) [CommRing HL] (𝒜 : (Fin r → ℤ) → AddSubgroup HL) [GradedRing 𝒜]
    (χ : HL →+* ℂ), ∃ θ : HL →+* AddMonoidAlgebra ℂ (Fin r → ℤ),
      (∀ k, ∀ x ∈ 𝒜 k, θ x = AddMonoidAlgebra.single k (χ x)) ∧ ∀ x, IsUnit x → χ x ≠ 0

noncomputable def step {r : ℕ} (q d : ℕ) (n : Fin r → ℕ) : Fin r → ℝ :=
  fun i => -Real.log q / (d * n i)

def LogIrr : Prop :=
  ∀ p p' a b : ℕ, p.Prime → p'.Prime → p ≠ p' → 0 < a → 0 < b →
    Irrational (Real.log (p ^ a : ℕ) / Real.log (p' ^ b : ℕ))

def InTensor {Z B : Type} [AddCommGroup B] [Module ℂ B] (E : Submodule ℂ (Z → ℂ)) (H : Z → B) : Prop :=
  ∃ (m : ℕ) (e : Fin m → Z → ℂ) (b : Fin m → B), (∀ j, e j ∈ E) ∧ ∀ z, H z = ∑ j, e j z • b j

def HeckeFormula : Prop :=
  ∀ (G : Type) [Group G] [MeasurableSpace G] [MeasurableMul G] (K V L : Subgroup G),
    MeasurableSet (K : Set G) →
  ∀ (μ : Measure G) (μV : Measure V) (μL : Measure L) [μ.IsMulLeftInvariant]
    [μV.IsMulLeftInvariant] [μL.IsMulLeftInvariant], μ K = 1 → μV {υ | υ.1 ∈ K} = 1 →
    μL {y | y.1 ∈ K} = 1 → (∀ g, ∃ υ ∈ V, ∃ y ∈ L, ∃ κ ∈ K, g = υ * y * κ) →
    (∀ y ∈ L, ∀ υ ∈ V, y * υ * y⁻¹ ∈ V) → (∀ υ ∈ V, ∀ y ∈ L, υ * y ∈ K → υ ∈ K ∧ y ∈ K) →
  ∀ δ : L → NNReal, (∀ (y : L) (E : Set G), MeasurableSet E →
      μV {υ | y.1⁻¹ * υ.1 * y.1 ∈ E} = δ y * μV {υ | υ.1 ∈ E}) →
  ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (f : G → ℂ) (Φ : G → B),
    (∀ g, ∀ κ ∈ K, f (g * κ) = f g) → (∃ T : Finset G, ∀ g, f g ≠ 0 → ∃ t ∈ T, t⁻¹ * g ∈ K) →
    (∀ g, ∀ κ ∈ K, Φ (g * κ) = Φ g) → (∀ g, ∀ υ ∈ V, Φ (υ * g) = Φ g) →
    ∫ g, f g • Φ g ∂μ = ∫ y : L, (((δ y : ℝ) : ℂ)⁻¹ * ∫ υ : V, f (υ * y) ∂μV) • Φ y ∂μL

def SplitCentreActsByCharacter₂ : Prop :=
  ∀ (r d : ℕ) (n : Fin r → ℕ) (p p' a b : ℕ), 0 < d → (∀ i, 0 < n i) → p.Prime → p'.Prime → p ≠ p' →
    0 < a → 0 < b → ∀ 𝒟 𝒟' : Hecke r,
  ∀ (G Gf X B : Type) [Group G] [Group Gf] [AddCommGroup X] [Module ℂ X] [NormedAddCommGroup B]
    [NormedSpace ℂ B] [CompleteSpace B] (A : Multiplicative (Fin r → ℝ) →* G) (V L1 : Subgroup G)
    (ρ : L1 →* Module.End ℂ B) (j : Gf →* G) (Pi : Gf →* Module.End ℂ X) (H : X →ₗ[ℂ] G → B)
    (Sph : Set X) (K : Set Gf) (G0 : Set G),
    (∀ t, ∀ υ ∈ V, A t * υ * (A t)⁻¹ ∈ V) → (∀ t, ∀ y ∈ L1, A t * y = y * A t) →
    (∀ ξ g, Continuous fun z => H ξ (A (.ofAdd z) * g)) →
    (∀ ξ g, ∀ υ ∈ V, ∀ y : L1, H ξ (υ * y * g) = ρ y (H ξ g)) →
    (∀ ξ g h, H (Pi h ξ) g = H ξ (g * j h)) → H ≠ 0 →
    (∀ ξ ∈ Sph, ∀ κ ∈ K, Pi κ ξ = ξ) →
    Submodule.span ℂ {x | ∃ h, ∃ ξ ∈ Sph, x = Pi h ξ} = ⊤ →
    (∀ g, ∃ υ ∈ V, ∃ y ∈ L1, ∃ t, ∃ g₀ ∈ G0, ∃ κ ∈ K, g = υ * y * A t * g₀ * j κ) →
    (∀ ξ ∈ Sph, ∀ g ∈ G0, 𝒟.Eigen (step (p ^ a) d n) (fun z => H ξ (A (.ofAdd z) * g)) ∧
      𝒟'.Eigen (step (p' ^ b) d n) (fun z => H ξ (A (.ofAdd z) * g))) →
    (∃ E : Submodule ℂ ((Fin r → ℝ) → ℂ), FiniteDimensional ℂ E ∧
      (∀ e ∈ E, ∀ t, (fun z => e (z + t)) ∈ E) ∧
      ∀ ξ g, InTensor E fun z => H ξ (A (.ofAdd z) * g)) ∧
    ∃ (D : (Fin r → ℝ) →₀ ℂ) (s : Fin r → ℂ) (H' : X →ₗ[ℂ] G → B),
      (∀ ξ g, H' ξ g = D.sum fun t c => c • H ξ (A (.ofAdd t) * g)) ∧ H' ≠ 0 ∧
      (∀ ξ g, ∀ υ ∈ V, ∀ y : L1, ∀ t, H' ξ (υ * y * A (.ofAdd t) * g) =
        Complex.exp (∑ i, s i * t i) • ρ y (H' ξ g)) ∧
      ∀ ξ g h, H' (Pi h ξ) g = H' ξ (g * j h)

end CellEstimates.MirabolicSeriesAndConstantTerms
