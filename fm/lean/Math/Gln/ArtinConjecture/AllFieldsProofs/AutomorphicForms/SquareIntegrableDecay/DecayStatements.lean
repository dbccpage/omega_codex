import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.SquareIntegrableDecay.NonCuspidalUnbalancedStatement
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open AutomorphicCohomology (tN pulledBackGeneralLinearLevel Form dExt dCod SqI formSmoothing IsOrthogonalToCuspForms heckeActionForm Calc SmoothingProperties)
open ArtinGalois.ArchimedeanStandardDatum (ForallGeneralLinearData SymmetricSpaceGL₂ WignerLemmaHarmonicForms)
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

def sD (𝕜 : Type) [Field 𝕜] [Algebra ℝ 𝕜] (n a : ℕ) (t : ℝ) : GL (Fin n) 𝕜 :=
  Units.map (Matrix.diagonalRingHom (Fin n) 𝕜).toMonoidHom
    (MulEquiv.piUnits.symm fun i : Fin n => Units.map (algebraMap ℝ 𝕜).toMonoidHom
      (Units.mk0 (Real.exp (if (i : ℕ) < a then ((n : ℝ) - a) * t else -(a : ℝ) * t)) (Real.exp_pos _).ne'))

def sA (K : CharactersWithLocalConditions.Fld) [NumberField K] (n a : ℕ) (t : ℝ) : AutomorphicRepresentationsGL.GA K (Fin n) :=
  ((fun _ => sD ℝ n a t, fun _ => sD ℂ n a t), 1)

def HasUniformSplitDecay {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) : Prop :=
  ∀ a : ℕ, 0 < a → a < n → ∀ Ω : Set (AutomorphicRepresentationsGL.GA K (Fin n)), IsCompact Ω → ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    ∀ x ∈ Ω, ‖F (sA K n a m * x)‖ ≤ ε * Real.exp ((Module.finrank ℚ K : ℝ) * a * ((n : ℝ) - a) * n * m / 2)

def ZDecay : Prop := LocallySymmetricDeRham.EulerPoincareProperties → Calc → SmoothingProperties → ForallGeneralLinearData fun E _ _ n _ _ l u =>
  ∀ (L : Level ℂ (GLa E (n + 1))) (S : Finset (Pl E)) ψ Φ, ArtinGalois.RCt.IsLevelOutsideGL L S → Form u.w u.Γ (pulledBackGeneralLinearLevel L) ψ → SqI u.d.g ψ →
    EulerPoincareKernel (SymmetricSpaceGL₂ E n) u.d.g.μG Φ → formSmoothing u.w u.d.g.μG Φ ψ = ψ → ∀ p, HasUniformSplitDecay (fun x => ψ (u.d.g.e x) p)

def EigToDatB : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (J : ∀ v : Pl K, Subgroup (GLv (Fin n) v))
  (V : Finset (Pl K)) (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (lam : (K →+* ℂ) → Multiset ℂ) (c : Pl K → ℕ → ℂ) (d : ℕ),
  1 ≤ n → TwistedTraceFormula.S.Lvl J → (∀ v ∈ V, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin n)) → TwistedTraceFormula.S.Hyp J F → TwistedTraceFormula.S.HUm F → TwistedTraceFormula.S.KTd d F →
  (∀ τ, TwistedTraceFormula.S.HasGelfandEigenvalues F τ (lam τ)) →
  (∀ v ∈ V, ∀ k ∈ Finset.Icc 1 n, ∀ a : AutomorphicRepresentationsGL.GA K (Fin n), TwistedTraceFormula.S.hR v k (fun x => F (a.1, x)) a.2 = c v k * F a) →
  HasUniformSplitDecay F →
  ∃ B : AutomorphicTensorProduct.Isob K, 2 ≤ Multiset.card B ∧ AutomorphicTensorProduct.rank B = n ∧ (∀ τ, (B.bind fun π => π.f.inf τ) = lam τ) ∧
    (∀ v ∈ V, AutomorphicTensorProduct.SphI B v ∧ ∀ k ∈ Finset.Icc 1 n, c v k = UnitaryTraceFormula.ev v n k (AutomorphicTensorProduct.satI B v)) ∧
    (∀ v, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin n) → AutomorphicTensorProduct.SphI B v) ∧
    (∀ e : Pl K → ℕ, (∀ v, TwistedTraceFormula.S.LocalPrincipalCongruenceSet v n (e v) ⊆ (J v : Set (GLv (Fin n) v))) → ∀ π ∈ B, TwistedTraceFormula.S.HasLevelAndKTypeDegree e d π.f) ∧
    ¬∃ x : ℝ, ∀ π ∈ B, (π.f.twAbs x).Unitary

def BalancedIsobaricSumExponent : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (N : ℕ) (B : AutomorphicTensorProduct.Isob K) (S : Finset (Pl K)) (c : Pl K → ℕ → ℂ)
  (w : ℝ), AutomorphicTensorProduct.rank B = N → (∀ π ∈ B, (π.f.twAbs (((N : ℂ) - π.rk) / 2)).IsRegularAlgebraic) →
  (∀ v ∉ S, AutomorphicTensorProduct.SphI B v ∧ ∀ k ∈ Finset.Icc 1 N, c v k = UnitaryTraceFormula.ev v N k (AutomorphicTensorProduct.satI B v)) → IsBalancedOfWeight w N c →
  ∃ x : ℝ, ∀ π ∈ B, (π.f.twAbs x).Unitary

def PsiBOf : Prop := ZDecay → EigToDatB → BalancedIsobaricSumExponent → NonCuspidalUnbalanced

end ArtinAllFieldsProofs.P3_11
