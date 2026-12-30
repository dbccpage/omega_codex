import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.Statement
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.LocalHypotheses
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
def HeckeM {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} {n : ℕ} (ρ : Rp (GLv (Fin n) v))
    (α : Fin n → ℂ) : Prop := ρ.Sph ∧ ∃ z : Fin n → ℂ,
  AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace (borel n) (fun _ => triv _) z) ρ ∧ ∀ a, α a = (SymplecticTransfer.qv v : ℂ) ^ (-z a)
abbrev ms {n : ℕ} (α : Fin n → ℂ) : Multiset ℂ := Finset.univ.val.map α
def JacquetShalikaIsobaricClassification : Prop := ∀ (K : Type) [Field K] [NumberField K] (r r' : ℕ) (n : Fin r → ℕ) (n' : Fin r' → ℕ)
  (π : ∀ i, Cusp K (Fin (n i))) (π' : ∀ j, Cusp K (Fin (n' j))), (∀ i, 0 < n i) → (∀ j, 0 < n' j) →
  ∑ i, n i = ∑ j, n' j → (∀ᶠ v in cofinite, ∃ (t : ∀ i, Fin (n i) → ℂ) (t' : ∀ j, Fin (n' j) → ℂ),
    (∀ i, HeckeM ((π i).loc v) (t i)) ∧ (∀ j, HeckeM ((π' j).loc v) (t' j)) ∧ ∑ i, ms (t i) = ∑ j, ms (t' j)) →
  ∃ e : Fin r ≃ Fin r', ∀ i, ∃ h : n' (e i) = n i, LocalHarmonicAnalysis.CuspIsometricEquivalent (π i) (h ▸ π' (e i))
section
variable {K : SymmetricPowerDeduction.TotallyRealSubfield} {n m : ℕ}
abbrev rp (w : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K) : RP K.K := ⟨w, K.tr.isReal w⟩
def HeckeS (π : Cusp K.K (Fin n)) (S : Finset (SymmetricPowerDeduction.Pl K)) (α : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K → Fin n → ℂ) : Prop :=
  ∀ v, Sum.inl v ∉ S → HeckeM (π.loc v) (α v)
def SymAt (S : Finset (SymmetricPowerDeduction.Pl K)) (α : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K → Fin n → ℂ) (s a : ℂ) : Prop :=
  HasProd (fun v : SymmetricPowerDeduction.AutomorphicData.Out S => (SymplecticTransfer.iSym (α v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)))⁻¹) a
def tR (π : Cusp K.K (Fin n)) (π' : Cusp K.K (Fin m)) (w : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K) : locR.Par :=
  tenP (l := locR) (π.parR (rp w)) (π'.parR (rp w))
def Cont (P : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K → Polynomial ℂ) (θ : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K → locR.Par) (Q f : ℂ → ℂ) : Prop := ∃ x₀ : ℝ,
  ∀ s : ℂ, x₀ < s.re → ∃ a, HasProd (fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) a ∧
    f s * ∏ w, ParameterLFactorInv (θ w) s = Q s * a
def RankinSelbergFunctionalEquation₅ (π : Cusp K.K (Fin n)) (π' : Cusp K.K (Fin m)) (P Pd : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K → Polynomial ℂ)
    (ε : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K → ℂ → ℂ) (Q f : ℂ → ℂ) : Prop := ∃ g, Differentiable ℂ f ∧ Differentiable ℂ g ∧
  Cont P (tR π π') Q f ∧ Cont Pd (fun w => dualP (tR π π' w)) (fun s => Q (1 - s)) g ∧
  ∀ s, f s = (∏ᶠ v, ε v s) * (∏ w, parameterEpsilon (tR π π' w) s) * g (1 - s)
def Strip (f : ℂ → ℂ) : Prop := ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ C
end
def SymmetricSquareHolomorphy : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (r : ℕ) (π : Cusp K.K (Fin r)) (ω : Hecke K.K) (u : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K → ℝ),
  2 ≤ r → Cen π.1 0 → π.IsCC ω →
  (∀ w (y : ℝˣ), (ω.re (rp w) y : ℂ) ^ 2 = ((|(y : ℝ)| : ℝ) : ℂ) ^ (u w * Complex.I)) →
  ∀ᶠ S : Finset (SymmetricPowerDeduction.Pl K) in atTop, ∀ α, HeckeS π S α → ∃ (N : SymmetricPowerDeduction.TotallyRealFieldInfinitePlace K → ℕ) (F : ℂ → ℂ) (x₀ : ℝ),
    MeromorphicOn F Set.univ ∧ DifferentiableOn ℂ F {0, 1}ᶜ ∧ ∀ s : ℂ, x₀ < s.re → ∃ a, SymAt S α s a ∧
      F s = a * ∏ w, (Complex.Gammaℝ (r * s - r + 1 + u w * Complex.I))⁻¹ ^ N w
def SymExtSquareNonvanishing : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (n : ℕ) (π : Cusp K.K (Fin n)) (S : Finset (SymmetricPowerDeduction.Pl K)) α (L : ℂ → ℂ)
  (x₀ : ℝ), 0 < n → π.Unitary → HeckeS π S α → MeromorphicOn L Set.univ →
  (∀ s : ℂ, x₀ < s.re → SymAt S α s (L s)) → ∀ s : ℂ, s.re = 1 → meromorphicOrderAt L s ≤ 0
def CogdellRankinSelbergNiceUnequalRank : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (n m : ℕ) (π : Cusp K.K (Fin n)) (π' : Cusp K.K (Fin m)) P Pd ε,
  0 < m → m < n → π.Unitary → π'.Unitary →
  (∀ v, LEpsilonFactorsOfLt (π.loc v) (π'.loc v) (psi (pt K v)) (P v) (Pd v) (ε v)) → ∃ f, RankinSelbergFunctionalEquation₅ π π' P Pd ε 1 f ∧ Strip f
def CogdellRankinSelbergNiceEqualRank : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (n : ℕ) (π π' : Cusp K.K (Fin n)) P Pd ε, 0 < n → π.Unitary → π'.Unitary →
  (∀ v, LEpsilonFactorsOfEq (π.loc v) (π'.loc v) (psi (pt K v)) (P v) (Pd v) (ε v)) →
  ((∀ σ : ℝ, ¬ LocalHarmonicAnalysis.CuspIsometricEquivalent π.dual (π'.twAbs (σ * Complex.I))) → ∃ f, RankinSelbergFunctionalEquation₅ π π' P Pd ε 1 f ∧ Strip f) ∧
  ∀ σ : ℝ, LocalHarmonicAnalysis.CuspIsometricEquivalent π.dual (π'.twAbs (σ * Complex.I)) →
    ∃ f, RankinSelbergFunctionalEquation₅ π π' P Pd ε (fun s => (s - σ * Complex.I) * (s - 1 - σ * Complex.I)) f ∧
      f (σ * Complex.I) ≠ 0 ∧ f (1 + σ * Complex.I) ≠ 0
def CogdellRankinSelbergNonvanishing : Prop := ∀ (K : SymmetricPowerDeduction.TotallyRealSubfield) (n m : ℕ) (π : Cusp K.K (Fin n)) (π' : Cusp K.K (Fin m))
  (P Pd : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K → Polynomial ℂ) (ε : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K → ℂ → ℂ) (Λ : ℂ → ℂ), 0 < m → m ≤ n → π.Unitary → π'.Unitary →
  (∀ v, HasPairLAndEpsilonFactors (π.loc v) (π'.loc v) (psi (pt K v)) (P v) (Pd v) (ε v)) → MeromorphicOn Λ Set.univ →
  Cont P (tR π π') 1 Λ → ∀ s : ℂ, 1 ≤ s.re → meromorphicOrderAt Λ s ≤ 0
end AutomorphicRepresentationsGL
