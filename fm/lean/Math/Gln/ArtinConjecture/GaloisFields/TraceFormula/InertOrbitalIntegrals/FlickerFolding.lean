import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertSteps
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

def X3foldSt : Prop := ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (lam : ℂ),
    LocalCorrespondence.IsLocalLanglandsData a εf rr → Q.Lam εf lam → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∃ (c : Fin 3 → kˣ) (j : ℤ),
    ∀ (ω ωP : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ (σ' : LocalCorrespondence.Irr Q.x (r' + 1)), σ'.Generic → HasExponentsBelowHalf σ' → σ'.IsCentralCharacter ωP → ∀ W' ∈ σ'.Wh Q.Dx.ψ⁻¹,
      ∃ (A : Finset (Q.x.G (r' + 1))) (w : Q.x.G (r' + 1) → ℂ) (C₀ : ℝ),
        (∀ s : ℂ, C₀ < s.re → Q.InertUnfoldedZetaIntegral (m + 1) (r' + 1) Φ W' s =
          ∑ g ∈ A, w g * Q.absDetPow g s * Q.flickerIntegral (fun h => W' (h * g)) (Q.InertPartialOrbitalIntegral (m + 1) (r' + 1) Φ g.val) (2 * s)) ∧
        ∀ s : ℂ, s.re < -C₀ → Q.InertDualZetaIntegral (m + 1) (r' + 1) (Q.InertWhittakerOfTestFunction Φ) W' s =
          Q.inertProportionalityFactor c j lam ωP s * ∑ g ∈ A, w g * Q.absDetPow g s *
            Q.dualFlickerIntegral (fun h => W' (h * g)) (Q.InertPartialOrbitalIntegral (m + 1) (r' + 1) Φ g.val) (1 - 2 * s)

def X3contSt : Prop := ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
  ∀ (Q : QL G), IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∃ C' : ℝ,
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ (σ' : LocalCorrespondence.Irr Q.x (r' + 1)), σ'.Generic → HasExponentsBelowHalf σ' → ∀ W' ∈ σ'.Wh Q.Dx.ψ⁻¹,
      ∃ (d : ℕ) (cf : ℕ → ℂ), ∀ s : ℂ, C' < s.re →
        HasSum (fun n : ℕ => cf n * ((Q.x.q : ℂ) ^ (-s)) ^ n) (Q.InertUnfoldedZetaIntegral (m + 1) (r' + 1) Φ W' s * ((Q.x.q : ℂ) ^ (-s)) ^ d)

def X3fold : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  InertWhittakerPointwiseFormula (F := F) (k := k) → X3foldSt (F := F) (k := k)
def X3cont : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], X3contSt (F := F) (k := k)
def X3b : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  X3foldSt (F := F) (k := k) → X3contSt (F := F) (k := k) → InertFoldingGammaIdentity (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
