import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.SquareIntegrableDecay.DecayStatements
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.DeterminantTwists
set_option autoImplicit false
open NumberField MeasureTheory Matrix
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

def Refl {n : ℕ} (l : UnitaryConverseTheorem.Lev n) (a : ℕ) : Prop :=
  0 < a ∧ a < n ∧ ∀ j j' : Fin n, l.β.blk j = l.β.blk j' → ((j : ℕ) < a ↔ (j' : ℕ) < a)

def HasPointwiseSplitDecay {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} {E : Type} [NormedAddCommGroup E] (Φ : AutomorphicRepresentationsGL.GA K (Fin n) → E) (a : ℕ) :
    Prop :=
  ∀ (x : AutomorphicRepresentationsGL.GA K (Fin n)) (ε : ℝ), 0 < ε → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    ‖Φ (sA K n a m * x)‖ ≤ ε * Real.exp ((Module.finrank ℚ K : ℝ) * a * ((n : ℝ) - a) * n * m / 2)

def DecayOfConstantTerm : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (J : ∀ v : Pl K, Subgroup (GLv (Fin n) v))
  (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (lam : (K →+* ℂ) → Multiset ℂ) (l : UnitaryConverseTheorem.Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i)))
  (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) (ν : Measure (TwistedTraceFormula.S.UB K l.β)) (E : Set (TwistedTraceFormula.S.UB K l.β)), TwistedTraceFormula.S.MinimalConstantTermHyp J F lam l ν E →
  (∀ a, UnitaryConverseTheorem.IsBoundedLeviCuspForm₂ l (TwistedTraceFormula.S.constantTermOnLevi l ν E F a)) →
  (∀ Ω : Set (AutomorphicRepresentationsGL.GA K (Fin n)), IsCompact Ω → ∃ M : ℝ, ∀ y, ∀ a ∈ Ω, ‖TwistedTraceFormula.S.constantTermOnLevi l ν E F a y‖ ≤ M) →
  HasUniformSplitDecay F → ∀ a, Refl l a → HasPointwiseSplitDecay (TwistedTraceFormula.S.Phi0 l R ν E F) a

def ExponentExpansionWithDecay : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (J : ∀ v : Pl K, Subgroup (GLv (Fin n) v))
  (V : Finset (Pl K)) (lam : (K →+* ℂ) → Multiset ℂ) (c : Pl K → ℕ → ℂ) (d : ℕ) (l : UnitaryConverseTheorem.Lev n)
  (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) (Φ₀ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E),
  1 ≤ n → Continuous Φ₀ → (∃ a, Φ₀ a ≠ 0) →
  (∀ (y : UnitaryConverseTheorem.L1 K l) (p : UnitaryConverseTheorem.GLAdeles K n) (a : AutomorphicRepresentationsGL.GA K (Fin n)), UnitaryConverseTheorem.HasLeviComponent₂ l y p → Φ₀ (p * a) = R.B.ρ y (Φ₀ a)) →
  TwistedTraceFormula.S.TransK J V lam c d Φ₀ → (∀ a, Refl l a → HasPointwiseSplitDecay Φ₀ a) →
  ∃ z Φ, TwistedTraceFormula.S.IsInducedRepresentationElement l z R Φ ∧ TwistedTraceFormula.S.TransK J V lam c d Φ ∧ ∀ a, Refl l a → HasPointwiseSplitDecay Φ a

def ExpNe : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (l : UnitaryConverseTheorem.Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i)))
  (z : Fin l.β.r → ℂ) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ) (Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E) (a : ℕ),
  TwistedTraceFormula.S.IsInducedRepresentationElement l z R Φ → Refl l a → HasPointwiseSplitDecay Φ a → ¬∀ i j, (z i).re = (z j).re

def CuspidalConstantTermUnequalExp : Prop := ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K] (n : ℕ) (J : ∀ v : Pl K, Subgroup (GLv (Fin n) v))
  (V : Finset (Pl K)) (F : AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) (lam : (K →+* ℂ) → Multiset ℂ) (c : Pl K → ℕ → ℂ) (β : SymplecticTransfer.Blocks n)
  (d : ℕ), 1 ≤ n → TwistedTraceFormula.S.Lvl J → (∀ v ∈ V, J v = SymplecticTransfer.IntegralGLSubgroup v (Fin n)) → TwistedTraceFormula.S.Hyp J F → TwistedTraceFormula.S.HUm F → TwistedTraceFormula.S.KTd d F →
  (∀ τ, TwistedTraceFormula.S.HasGelfandEigenvalues F τ (lam τ)) → TwistedTraceFormula.S.HkE V c F → 2 ≤ β.r → ¬TwistedTraceFormula.S.CTz β F → (∀ β', TwistedTraceFormula.S.Fine β β' → TwistedTraceFormula.S.CTz β' F) →
  HasUniformSplitDecay F →
  ∃ (l : UnitaryConverseTheorem.Lev n) (ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))) (z : Fin l.β.r → ℂ) (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ)
    (Φ : AutomorphicRepresentationsGL.GA K (Fin n) → R.B.E), l.β = β ∧ TwistedTraceFormula.S.IsInducedRepresentationElement l z R Φ ∧ TwistedTraceFormula.S.Trans J V lam c Φ ∧ TwistedTraceFormula.S.BlockCoefficientsGelfandEigenvalues l R ∧
      (∀ ℓ : R.B.E →L[ℂ] ℂ, TwistedTraceFormula.S.KTd d fun a => ℓ (Φ a)) ∧ (∀ i, ∃ ψ ∈ (ρ i).fin, ψ ≠ 0 ∧ TwistedTraceFormula.S.KTd d ψ) ∧
      ¬∀ i j, (z i).re = (z j).re

def CuspidalConstantTermOfDecay : Prop := TwistedTraceFormula.S.LeviBoundedCuspForm → TwistedTraceFormula.S.TSpecS → TwistedTraceFormula.S.ConstantTermEquivariant → TwistedTraceFormula.S.ConstantTermInheritsProperties → ExponentExpansionWithDecay → TwistedTraceFormula.S.InducedBoundedDegreeVector → DecayOfConstantTerm → ExpNe →
  CuspidalConstantTermUnequalExp

def EigToDatBOf : Prop := TwistedTraceFormula.S.ExistsNonzeroConstantTermSmooth → CuspidalConstantTermUnequalExp → TwistedTraceFormula.S.SphericalOfConstantTerm → TwistedTraceFormula.S.SatakeOfConstantTerm → TwistedTraceFormula.S.InfCharOfConstantTermBlock → TwistedTraceFormula.S.LevelConstantTermDegree → TwistedTraceFormula.S.TwInf →
  TwistedTraceFormula.S.TwSat → TwistedTraceFormula.S.TwLvl' → EigToDatB

end ArtinAllFieldsProofs.P3_11
