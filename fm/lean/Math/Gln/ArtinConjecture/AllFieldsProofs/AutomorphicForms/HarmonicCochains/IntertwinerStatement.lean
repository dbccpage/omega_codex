import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.HarmonicCochains.Statement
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

def PTx (u : ArtinGalois.ArchimedeanStandardDatum.GeneralLinearDatum₂ l) (Zs : Submodule ℂ u.d.g.π.E) (X : SymplecticTransfer.URep (ArtinGalois.ArchimedeanStandardDatum.GiN E n)) (L : Level ℂ (GLa E (n + 1)))
    (p : ℕ) (m : Pl E → ℕ) (x : Pl E → Fin (n + 1) → ℂˣ) : Submodule ℂ (X.E →L[ℂ] u.d.g.π.E) :=
  BoundedIntertwiners X u.d.g.π u.d.g.j1 ⊓
    { carrier := {T | ∀ z, T z ∈ PUx u Zs L p m x}
      add_mem' := fun ha hb z => by simpa using add_mem (ha z) (hb z)
      zero_mem' := fun z => by simp
      smul_mem' := fun c T h z => by simpa using Submodule.smul_mem _ c (h z) }

end defs

def ClassExp2 : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (n : ℕ) [SimpleTraceFormula.LG (ArtinGalois.ArchimedeanStandardDatum.GiN E n)]
  [SimpleTraceFormula.LG (GfN E n)] (wt : (E →+* ℂ) → Fin (n + 1) → ℤ) (V : Type) [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GLq E (n + 1)) V) (p : ℕ) (m : Pl E → ℕ) (S : Finset (Pl E)) (T : Type) [CommRing T]
  [Algebra ℂ T] (a : (principalCongruenceLevel₄ E (n + 1) m).Act T) (θ : T →ₐ[ℂ] ℂ) (Pi : AutomorphicRepresentationsGL.Cusp E (Fin (n + 1))) (v : AbsoluteValue ℂ ℝ)
  (x : Pl E → Fin (n + 1) → ℂˣ), BettiBoundHypotheses wt ρ p m S a θ Pi v x → ∀ M : BModel wt ρ m a Pi,
  ∃ X : SymplecticTransfer.URep (ArtinGalois.ArchimedeanStandardDatum.GiN E n), ArchimedeanRepOccursIn M.u M.Zs X ∧ ∀ (s : Finset ℕ) (nn : ℕ → ℕ) (g : ∀ k, Fin (nn k) → M.u.M.Y),
    (∀ k ∈ s, ∀ i, g k i ∈ Y3x M.u M.Zs (principalCongruenceLevel₄ E (n + 1) m) p m x k) → (∀ k ∈ s, LinearIndependent ℂ (g k)) →
    ((∑ k ∈ s, nn k : ℕ) : Cardinal) ≤
      Module.rank ℂ (M.u.w.RelativeLieCochains (ur X)) * Module.rank ℂ (PTx M.u M.Zs X (principalCongruenceLevel₄ E (n + 1) m) p m x)

def ClassLine2 : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (n : ℕ) [SimpleTraceFormula.LG (ArtinGalois.ArchimedeanStandardDatum.GiN E n)]
  [SimpleTraceFormula.LG (GfN E n)] (wt : (E →+* ℂ) → Fin (n + 1) → ℤ) (V : Type) [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GLq E (n + 1)) V) (p : ℕ) (m : Pl E → ℕ) (S : Finset (Pl E)) (T : Type) [CommRing T]
  [Algebra ℂ T] (a : (principalCongruenceLevel₄ E (n + 1) m).Act T) (θ : T →ₐ[ℂ] ℂ) (Pi : AutomorphicRepresentationsGL.Cusp E (Fin (n + 1))) (v : AbsoluteValue ℂ ℝ)
  (x : Pl E → Fin (n + 1) → ℂˣ), BettiBoundHypotheses wt ρ p m S a θ Pi v x → ∀ (M : BModel wt ρ m a Pi) (X : SymplecticTransfer.URep (ArtinGalois.ArchimedeanStandardDatum.GiN E n)),
  ArchimedeanRepOccursIn M.u M.Zs X → Module.rank ℂ (PTx M.u M.Zs X (principalCongruenceLevel₄ E (n + 1) m) p m x) ≤ 1

def ClassOf2 : Prop := ClassExp2 → ClassCo → ClassLine2 → BettiClassBound

end ThetaMeasures
