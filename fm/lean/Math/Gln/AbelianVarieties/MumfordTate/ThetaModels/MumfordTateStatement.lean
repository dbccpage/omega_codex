import Gln.AbelianVarieties.MumfordTate.ThetaModels.TateRationalStatement
import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.Defs

open Abc.AbelianVariety Abc.AbelianVariety.Torus Abc.Galois AlgebraicGeometry

namespace MumfordTateTateForms

variable {g n : ℕ}

def MumfordTateIdeal (b : Fin n → Fin g → ℂ) : Set (MvPolynomial (Fin n × Fin n) ℚ) :=
  ⋃₀ {I | (∀ q ∈ I, ∀ z h, z ≠ 0 → IsHodgeMatrix b z h →
      MvPolynomial.aeval (fun s => h s.1 s.2) q = 0) ∧
    ∀ x y : Matrix (Fin n) (Fin n) ℂ, (∀ q ∈ I, MvPolynomial.aeval (fun s => x s.1 s.2) q = 0) →
      (∀ q ∈ I, MvPolynomial.aeval (fun s => y s.1 s.2) q = 0) →
      ∀ q ∈ I, MvPolynomial.aeval (fun s => (x * y) s.1 s.2) q = 0}

def MumfordTateTensor : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (e : AlgebraicClosure ℚ →+* ℂ) (A : Variety K) (g : ℕ), varietyDimension A = g →
    ∀ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : (Fin g → ℂ) →+ ComplexPoints A e),
      IsExponential t u → ∀ b : Module.Basis (Fin (g + g)) ℤ u.ker,
        (∀ z, ∃! h, IsHodgeMatrix (fun i => (b i : Fin g → ℂ)) z h) ∧
        ∀ (k l : ℕ) [Fact l.Prime],
          (padicSpan (Submodule.span ℚ (HodgeForms (fun i => (b i : Fin g → ℂ)) k)) l : Set _)
            = TateForms u (fun i => (b i : Fin g → ℂ))
              (G := fun σ => ∀ z ∈ K, σ (e z) = e z) (fun _ h => conjugation A h) l k

def MumfordTate : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (e : AlgebraicClosure ℚ →+* ℂ) (A : Variety K) (g : ℕ), varietyDimension A = g →
    ∀ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : (Fin g → ℂ) →+ ComplexPoints A e),
      IsExponential t u → ∀ (b : Module.Basis (Fin (g + g)) ℤ u.ker) (l : ℕ) [Fact l.Prime],
        ∃ F₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ F₀ ∧
          ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → F₀ ≤ F →
            (Ideal.span (MvPolynomial.map (algebraMap ℚ ℚ_[l]) ''
                MumfordTateIdeal fun i => (b i : Fin g → ℂ)) : Set _) =
              {p | ∀ (σ : ℂ ≃+* ℂ) (h : ∀ z ∈ K, σ (e z) = e z), (∀ z ∈ F, σ z = z) →
                ∀ R, IsTateMatrix u (fun i => (b i : Fin g → ℂ)) l (conjugation A h) R →
                  MvPolynomial.eval (fun s : Fin (g + g) × Fin (g + g) => (R s.1 s.2 : ℚ_[l])) p = 0}

end MumfordTateTateForms
