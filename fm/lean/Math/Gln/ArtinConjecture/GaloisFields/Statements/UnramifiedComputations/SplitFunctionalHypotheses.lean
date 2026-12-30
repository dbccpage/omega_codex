import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitWeight
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.Hypotheses
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertSteps
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.PowerSums
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution
open ArtinGalois.EllipticWhittakerLocal

def Unit {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) : Prop :=
  ∃ B : σ.V →ₗ⋆[ℂ] σ.V →ₗ[ℂ] ℂ, (∀ a b, B a b = conj (B b a)) ∧ (∀ a, a ≠ 0 → 0 < (B a a).re) ∧
    ∀ g a b, B (σ.π g a) (σ.π g b) = B a b

def HasLocalSatakeParameters {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (v₀ : σ.V) (α : Multiset ℂ) : Prop :=
  α.card = n ∧ (∀ k ∈ RamanujanSelberg.KO x.v n, σ.π k v₀ = v₀) ∧ ∀ ϖ : x.Kˣ, RamanujanSelberg.Unif x.v ϖ → ∀ i ≤ n,
    (∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO x.v n) ((RamanujanSelberg.blockScalarDiagonal i ϖ : x.G n) : x.G n ⧸ RamanujanSelberg.KO x.v n), σ.π h.out v₀) =
      (((Real.sqrt (x.q : ℝ)) ^ (i * (n - i)) : ℝ) * α.esymm i : ℂ) • v₀

def LuoRudnickSarnakBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : RamanujanSelberg.Form F), ArtinGalois.Aut.Sph f.φ →
  ArtinGalois.Pair.Bd (1 / ((f.n : ℝ) ^ 2 + 1)) (ArtinGalois.Pair.cuspFormDatum f)

def LocalComponentGenericUnitary : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) (w : RamanujanSelberg.Pl k) (φ : RamanujanSelberg.G k n → ℂ)
  (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n), ArtinGalois.Aut.Loc w φ σ → σ.Generic ∧ Unit σ

def KirillovFormInvariant : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (m : ℕ) (σ : LocalCorrespondence.Irr x (m + 1)), σ.Generic → Unit σ →
  ∀ W ∈ σ.Wh D.ψ, ∀ W₁ ∈ σ.Wh D.ψ, ∀ g : x.G (m + 1),
    kirD D (fun a => W (a * g)) (fun a => W₁ (a * g)) = kirD D W W₁

def DualUniq : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ σ₂ σ₃ : LocalCorrespondence.Irr x n), σ.IsDual σ₂ → σ.IsDual σ₃ → σ₂.Iso σ₃

def SphOne : Prop := ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n) (v w : σ.V), (∀ k ∈ RamanujanSelberg.KO x.v n, σ.π k v = v) →
  (∀ k ∈ RamanujanSelberg.KO x.v n, σ.π k w = w) → v ≠ 0 → ∃ c : ℂ, w = c • v

def CasselmanShalikaCauchyIdentity : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (m : ℕ) (σ : LocalCorrespondence.Irr x (m + 1)) (v₀ : σ.V) (α : Multiset ℂ),
  σ.Generic → Unit σ → v₀ ≠ 0 → HasLocalSatakeParameters σ v₀ α → (∀ y : x.K, ‖y‖ ≤ 1 → D.ψ y = 1) →
  (∃ y : x.K, ‖y‖ ≤ x.q ∧ D.ψ y ≠ 1) →
  ∃ W ∈ σ.Wh D.ψ, W 1 = 1 ∧ (∀ g, ∀ k ∈ RamanujanSelberg.KO x.v (m + 1), W (g * k) = W g) ∧
    kirD D W W = ((D.dk m Set.univ).toReal : ℂ) * (1 - (x.q : ℂ) ^ (-((m : ℂ) + 1))) *
      ((α ×ˢ α).map fun p : ℂ × ℂ => (1 - p.1 * conj p.2 / (x.q : ℂ))⁻¹).prod

def SplitDistributionUnramified : Prop := ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k]
  [Algebra F k] (G : Glob F k) (Q : QS G) (t : Q.x.G (m + 1)), t.val.IsDiag →
  (∀ a b : Fin (m + 1), b.val = a.val + 1 →
    (∀ y : Q.x.K, ‖y‖ ≤ 1 → Q.D.ψ (t.val a a * (t.val b b)⁻¹ * y) = 1) ∧
    ∃ y : Q.x.K, ‖y‖ ≤ Q.x.q ∧ Q.D.ψ (t.val a a * (t.val b b)⁻¹ * y) ≠ 1) →
  ∃ a₀ κ : ℂ, κ ≠ 0 ∧ Q.SplitWhittakerOfTestFunction (ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity.splitCentreMaximalCompactIndicator Q t) 1 1 = κ ∧
    ∀ (c : ℂ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), c ≠ 0 →
    (∀ s, (Q.x.q : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) < ‖s.det‖ → ‖s.det‖ ≤ 1 → Φ s = c * ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity.splitCentreMaximalCompactIndicator Q t s) →
    ∀ (φ : RamanujanSelberg.G k (m + 1) → ℂ) (σ₁ : LocalCorrespondence.Irr Q.x (m + 1)),
      (∃ v : σ₁.V, v ≠ 0 ∧ ∀ g ∈ RamanujanSelberg.KO Q.x.v (m + 1), σ₁.π g v = v) → ArtinGalois.Aut.Loc Q.w φ σ₁ →
      (∃ σ₂ : LocalCorrespondence.Irr Q.x (m + 1), σ₁.IsDual σ₂) ∧ ∀ σ₂ : LocalCorrespondence.Irr Q.x (m + 1), σ₁.IsDual σ₂ →
        ∃ ρ : ℝ, C⁻¹ ≤ ρ ∧ ρ ≤ C ∧ Q.Bv Φ σ₁ σ₂ (c * a₀ * ρ) ∧ ∀ b : ℂ, Q.Bv Φ σ₁ σ₂ b → b = c * a₀ * ρ

def SplitDistributionUnramifiedOfInputs : Prop := LuoRudnickSarnakBound → WhittakerFunctionalUnique → KirillovInjectivity → KirillovFormInvariant → LocalComponentGenericUnitary → DualUniq → SphOne → CasselmanShalikaCauchyIdentity → SplitDistributionUnramified
end ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedSplitDistribution
