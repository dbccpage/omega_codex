import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.CentralCharacterArchimedeanData
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc SolubleTowers.Cv SolubleTowers.SmallParameters
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open ArtinGalois.Par ArtinGalois.Pair
namespace ArtinGaloisProofs.ConverseTheoremNiceness

def EulerFactorsBounded {k : Fld} [NumberField k] (η₀ : TotallyRealAndCMFunctoriality.Fam k) : Prop := ∃ (d : ℕ) (c : ℝ), c < 2 ∧ ∀ u : AutomorphicTensorProduct.Pl k, ∃ α : Multiset ℂ,
  α.card ≤ d ∧ (∀ a ∈ α, ‖a‖ ≤ (SymplecticTransfer.qv u : ℝ) ^ c) ∧ ∀ s, CompletedLFunctionTheory.LF η₀ u s = (α.map fun a => 1 - a * (SymplecticTransfer.qv u : ℂ) ^ (-s)).prod

def TwistP : Prop := ArtinGalois.LocalGlobalInputs.Lent2 → ArtinGalois.DeligneLocalConstants.Loc → ArtinGalois.AutomorphicParameterComparison.Lent → ArtinGalois.AutomorphicParameterComparison.FamilyOperationsComparison → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops →
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (k : Fld) [NumberField k] (F : Type) [Field F] [NumberField F] (σ : k ≃+* F) (n : ℕ), 0 < n →
  ∀ (S : Finset (RamanujanSelberg.Pl F)) (t : ∀ u : AutomorphicTensorProduct.Pl k, SimpleTraceFormula.SimpleSupercuspidalType u n) (V : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.WD (LocalCorrespondence.lf v) n), ArtinGalois.ConverseCentralCharacter.TypeFacts σ n t V →
  ∀ (φ : Fam F), φ.n = n + 1 → ArtinGalois.Par.Small φ → HasAutomorphicDeterminant r φ → ∀ (φX : AutomorphicRepresentation.Fam F φ.n) (φ₀ : TotallyRealAndCMFunctoriality.Fam k), ArtinGalois.ConverseCentralCharacter.ParFacts σ n φ φX φ₀ →
  ∀ (ρ : Cusp k (Fin n)) (lam : AutomorphicTensorProduct.Pl k → ℂ), TotallyRealFunctoriality.TwS (S.map (AutomorphicRepresentationsGL.plE σ).toEmbedding) t ρ lam →
  ∃ (τ : RamanujanSelberg.Form F) (ψ η : Fam F) (ηX : AutomorphicRepresentation.Fam F η.n), τ.n = n ∧ OfForm r τ ψ ∧ (∀ v ∈ S, ArtinGalois.ConverseMainTheoremsReduction.UTw (V v) (ψ.fin v)) ∧
    IsTensorFamily₃ φ ψ η ∧ IsSameParameterFamily η ηX ∧ AutomorphicRepComparison.FamPar σ ηX (CompletedLFunctionTheory.tenF (AutomorphicRepComparison.famC ρ) φ₀) ∧
    EulerFactorsBounded (CompletedLFunctionTheory.tenF (AutomorphicRepComparison.famC ρ) φ₀) ∧ EulerFactorsBounded (CompletedLFunctionTheory.dualF (CompletedLFunctionTheory.tenF (AutomorphicRepComparison.famC ρ) φ₀)) ∧ CompletedLFunctionTheory.HasBoundedInfiniteExponents (CompletedLFunctionTheory.tenF (AutomorphicRepComparison.famC ρ) φ₀) 1

def LocalFactorComparison : Prop := ArtinGalois.LocalGlobalInputs.Lent2 → ArtinGalois.DeligneLocalConstants.Loc → ArtinGalois.AutomorphicParameterComparison.Lent → ArtinGalois.AutomorphicParameterComparison.FamilyOperationsComparison →
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (k : Fld) [NumberField k] (F : Type) [Field F] [NumberField F] (σ : k ≃+* F),
  ∃ (D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (LocalCorrespondence.lf v)) (Φ : ∀ v : RamanujanSelberg.Pl F, (LocalCorrespondence.lf v).W), StdPsi D ∧ IsGeometricFrobeniusFamily Φ ∧
  ∀ (η : Fam F) (ηX : AutomorphicRepresentation.Fam F η.n) (η₀ : TotallyRealAndCMFunctoriality.Fam k), IsSameParameterFamily η ηX → AutomorphicRepComparison.FamPar σ ηX η₀ →
    (∀ v s, (η.fin v).WeilDeligneLFactorInv (Φ v) s = CompletedLFunctionTheory.LF η₀ (AutomorphicRepresentationsGL.plE σ v) s) ∧
    (∀ v s, (η.fin v).eps ε (Φ v) (D v).ψ s = CompletedLFunctionTheory.eF 1 η₀ (AutomorphicRepresentationsGL.plE σ v) s) ∧
    (∀ s, invLFactorInfinite η s = CompletedLFunctionTheory.LI η₀ s) ∧ (∀ s, epsilonInfinite η = CompletedLFunctionTheory.eI 1 η₀ s) ∧ epsilonInfinite η ≠ 0 ∧
    (∀ᶠ u in cofinite, ∀ s, CompletedLFunctionTheory.eF 1 η₀ u s = 1) ∧
    (∃ (b : ℂ) (B : ℝ), b ≠ 0 ∧ 0 < B ∧ ∀ s, ∏ᶠ u, CompletedLFunctionTheory.eF 1 η₀ u s = b * (B : ℂ) ^ s) ∧
    (∀ η', Dual η η' → ∃ η'X : AutomorphicRepresentation.Fam F η'.n, IsSameParameterFamily η' η'X ∧ AutomorphicRepComparison.FamPar σ η'X (CompletedLFunctionTheory.dualF η₀)) ∧
    (∀ v, (η.fin v).inv = ⊥ → ∀ a ∈ η₀.fin (AutomorphicRepresentationsGL.plE σ v), ¬ IsUnramifiedIrreducible a.1.1)

def EulerProductExtension : Prop := ∀ (k : Fld) [NumberField k] (η₀ : TotallyRealAndCMFunctoriality.Fam k) (E : ℂ → ℂ) (x₀ : ℝ), EulerFactorsBounded η₀ → Differentiable ℂ E →
  (∀ s : ℂ, x₀ < s.re → HasProd (fun u => (CompletedLFunctionTheory.LF η₀ u s)⁻¹) (E s)) →
  (∀ s : ℂ, 3 ≤ s.re → HasProd (fun u => (CompletedLFunctionTheory.LF η₀ u s)⁻¹) (E s)) ∧ ∃ C : ℝ, ∀ s : ℂ, 3 ≤ s.re → ‖E s‖ ≤ C

def PhragmenLindelofGrowth₂ : Prop := ∀ (k : Fld) [NumberField k] (η₀ : TotallyRealAndCMFunctoriality.Fam k) (E Ed Λ Λ' : ℂ → ℂ) (a : ℂ) (B : ℝ), CompletedLFunctionTheory.HasBoundedInfiniteExponents η₀ 1 →
  a ≠ 0 → 0 < B → Differentiable ℂ Λ → Differentiable ℂ Λ' → BoundedInVerticalStrips Λ → BoundedInVerticalStrips Λ' →
  (∀ s, E s = Λ s * CompletedLFunctionTheory.LI η₀ s) → (∀ s, Ed s = Λ' s * CompletedLFunctionTheory.LI (CompletedLFunctionTheory.dualF η₀) s) →
  (∀ s, E s * CompletedLFunctionTheory.LI (CompletedLFunctionTheory.dualF η₀) (1 - s) = a * (B : ℂ) ^ s * CompletedLFunctionTheory.LI η₀ s * Ed (1 - s)) →
  (∃ C : ℝ, ∀ s : ℂ, 3 ≤ s.re → ‖E s‖ ≤ C ∧ ‖Ed s‖ ≤ C) → RankinSelbergTheory.Poly E ∧ RankinSelbergTheory.Poly Ed

end ArtinGaloisProofs.ConverseTheoremNiceness
