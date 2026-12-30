import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SphericalLineInert
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitFunctionalHypotheses
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.KirillovProductConvergence

def iwasawaIntegralTerm {x : LocalCorrespondence.LF} {m : ℕ} (D : LocalCorrespondence.Ms x) (f : x.G m → ℂ) (a : Fin m → ℤ) : ℂ :=
  (∏ i : Fin m, (x.q : ℂ) ^ (((m : ℤ) - 1 - 2 * ((i : ℕ) : ℤ)) * a i)) *
    ∫ k : RamanujanSelberg.KO x.v m, LocalCorrespondence.ev f (Matrix.diagonal (fun i => (((D.ϖ ^ a i : x.Kˣ)) : x.K)) * ((k : x.G m) : Matrix (Fin m) (Fin m) x.K)) ∂D.dk m

def kf {x : LocalCorrespondence.LF} {m : ℕ} (W W₁ : x.G (m + 1) → ℂ) (h : x.G m) : ℂ :=
  LocalCorrespondence.ev W (ArtinGalois.EllipticWhittakerLocal.QL.d1 h.val) * conj (LocalCorrespondence.ev W₁ (ArtinGalois.EllipticWhittakerLocal.QL.d1 h.val))

def KirillovProductConverges : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (m : ℕ) (σ : LocalCorrespondence.Irr x (m + 1)), σ.Generic → ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.Unit σ →
  (∀ W ∈ σ.Wh D.ψ, ∀ W₁ ∈ σ.Wh D.ψ, ∀ a : Fin m → ℤ,
    Integrable (fun k : RamanujanSelberg.KO x.v m => LocalCorrespondence.ev (kf W W₁)
      (Matrix.diagonal (fun i => (((D.ϖ ^ a i : x.Kˣ)) : x.K)) * ((k : x.G m) : Matrix (Fin m) (Fin m) x.K))) (D.dk m)) ∧
  (∀ W ∈ σ.Wh D.ψ, ∀ W₁ ∈ σ.Wh D.ψ, Summable fun a => ‖iwasawaIntegralTerm D (kf W W₁) a‖) ∧
  ∀ W ∈ σ.Wh D.ψ, W ≠ 0 → ArtinGalois.EllipticWhittakerLocal.kirD D W W ≠ 0

def KirillovInvarianceOfConvergence : Prop := ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.LocalComponentGenericUnitary → ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution.KirillovFormInvariant → KirillovProductConverges → ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.KirillovFormInvariant

end ArtinGalois.AutomorphicHeckeAnalysis.KirillovProductConvergence
