import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BettiBound.Lemmas
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.TensorDescription
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL)
open AutomorphicCohomology (GfN eN pulledBackGeneralLinearLevel coefficientCohomology latticeCoefficientCohomology)
set_option linter.unusedSectionVars false
noncomputable section
namespace ThetaMeasures
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

section defs
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} [SimpleTraceFormula.LG (ArtinGalois.ArchimedeanStandardDatum.GiN E n)] [SimpleTraceFormula.LG (GfN E n)]
  {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}

def finiteAdelicAutomorphicRep (u : ArtinGalois.ArchimedeanStandardDatum.GeneralLinearDatum₂ l) : Representation ℂ (GfN E n) u.d.g.π.E :=
  (ArtinGalois.HarmonicCochainModel.toEnd u.d.g.π.E).comp (u.d.g.π.ρ.comp (u.d.g.e.symm.toMulEquiv.toMonoidHom.comp (MonoidHom.inr _ _)))

def PUx (u : ArtinGalois.ArchimedeanStandardDatum.GeneralLinearDatum₂ l) (Zs : Submodule ℂ u.d.g.π.E) (L : Level ℂ (GLa E (n + 1))) (p : ℕ) (m : Pl E → ℕ)
    (x : Pl E → Fin (n + 1) → ℂˣ) : Submodule ℂ u.d.g.π.E :=
  Zs ⊓ (⨅ k : (pulledBackGeneralLinearLevel L).K, LinearMap.ker (finiteAdelicAutomorphicRep u k.1 - LinearMap.id)) ⊓
    ⨅ (w : Pl E) (_ : Above p w) (e : Fin (n + 1) → ℤ) (_ : Monotone e),
      Module.End.maxGenEigenspace ((finiteAdelicAutomorphicRep u).asAlgebraHom (tG m w e)) ((∏ j, ((x w j ^ e j : ℂˣ) : ℂ)) * detNormTwistFactor l.ex w e)

def ArchimedeanRepOccursIn (u : ArtinGalois.ArchimedeanStandardDatum.GeneralLinearDatum₂ l) (Zs : Submodule ℂ u.d.g.π.E) (X : SymplecticTransfer.URep (ArtinGalois.ArchimedeanStandardDatum.GiN E n)) : Prop :=
  ∃ T ∈ BoundedIntertwiners X u.d.g.π u.d.g.j1, T ≠ 0 ∧ ∀ z, T z ∈ Zs

end defs

def ClassExp : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (n : ℕ) [SimpleTraceFormula.LG (ArtinGalois.ArchimedeanStandardDatum.GiN E n)]
  [SimpleTraceFormula.LG (GfN E n)] (wt : (E →+* ℂ) → Fin (n + 1) → ℤ) (V : Type) [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GLq E (n + 1)) V) (p : ℕ) (m : Pl E → ℕ) (S : Finset (Pl E)) (T : Type) [CommRing T]
  [Algebra ℂ T] (a : (principalCongruenceLevel₄ E (n + 1) m).Act T) (θ : T →ₐ[ℂ] ℂ) (Pi : AutomorphicRepresentationsGL.Cusp E (Fin (n + 1))) (v : AbsoluteValue ℂ ℝ)
  (x : Pl E → Fin (n + 1) → ℂˣ), BettiBoundHypotheses wt ρ p m S a θ Pi v x → ∀ M : BModel wt ρ m a Pi,
  ∃ X : SymplecticTransfer.URep (ArtinGalois.ArchimedeanStandardDatum.GiN E n), ArchimedeanRepOccursIn M.u M.Zs X ∧ ∀ (s : Finset ℕ) (nn : ℕ → ℕ) (g : ∀ k, Fin (nn k) → M.u.M.Y),
    (∀ k ∈ s, ∀ i, g k i ∈ Y3x M.u M.Zs (principalCongruenceLevel₄ E (n + 1) m) p m x k) → (∀ k ∈ s, LinearIndependent ℂ (g k)) →
    ((∑ k ∈ s, nn k : ℕ) : Cardinal) ≤ Module.rank ℂ (M.u.w.RelativeLieCochains (ur X)) * Module.rank ℂ (PUx M.u M.Zs (principalCongruenceLevel₄ E (n + 1) m) p m x)

def ClassCo : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (n : ℕ) [SimpleTraceFormula.LG (ArtinGalois.ArchimedeanStandardDatum.GiN E n)]
  [SimpleTraceFormula.LG (GfN E n)] (wt : (E →+* ℂ) → Fin (n + 1) → ℤ) (V : Type) [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GLq E (n + 1)) V) (p : ℕ) (m : Pl E → ℕ) (S : Finset (Pl E)) (T : Type) [CommRing T]
  [Algebra ℂ T] (a : (principalCongruenceLevel₄ E (n + 1) m).Act T) (θ : T →ₐ[ℂ] ℂ) (Pi : AutomorphicRepresentationsGL.Cusp E (Fin (n + 1))) (v : AbsoluteValue ℂ ℝ)
  (x : Pl E → Fin (n + 1) → ℂˣ), BettiBoundHypotheses wt ρ p m S a θ Pi v x → ∀ (M : BModel wt ρ m a Pi) (X : SymplecticTransfer.URep (ArtinGalois.ArchimedeanStandardDatum.GiN E n)),
  ArchimedeanRepOccursIn M.u M.Zs X → Module.rank ℂ (M.u.w.RelativeLieCochains (ur X)) ≤ 2 ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) * (n + 1))

def ClassLine : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (n : ℕ) [SimpleTraceFormula.LG (ArtinGalois.ArchimedeanStandardDatum.GiN E n)]
  [SimpleTraceFormula.LG (GfN E n)] (wt : (E →+* ℂ) → Fin (n + 1) → ℤ) (V : Type) [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GLq E (n + 1)) V) (p : ℕ) (m : Pl E → ℕ) (S : Finset (Pl E)) (T : Type) [CommRing T]
  [Algebra ℂ T] (a : (principalCongruenceLevel₄ E (n + 1) m).Act T) (θ : T →ₐ[ℂ] ℂ) (Pi : AutomorphicRepresentationsGL.Cusp E (Fin (n + 1))) (v : AbsoluteValue ℂ ℝ)
  (x : Pl E → Fin (n + 1) → ℂˣ), BettiBoundHypotheses wt ρ p m S a θ Pi v x → ∀ M : BModel wt ρ m a Pi,
  Module.rank ℂ (PUx M.u M.Zs (principalCongruenceLevel₄ E (n + 1) m) p m x) ≤ 1

def ClassOf : Prop := ClassExp → ClassCo → ClassLine → BettiClassBound

end ThetaMeasures
