import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BettiBound.Statement
import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.CuspidalCohomology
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
variable {T : Type} [CommRing T] [Algebra ℂ T]

def GeneralisedEigenspaceBound (H : ℕ → Type) [∀ k, AddCommGroup (H k)] [∀ k, Module T (H k)] (θ : T →ₐ[ℂ] ℂ) (B : ℕ) : Prop :=
  ∀ (s : Finset ℕ) (nn : ℕ → ℕ) (f : ∀ k, Fin (nn k) → H k), (∀ k ∈ s, ∀ i, f k i ∈ gEig (H k) θ) →
    (∀ k ∈ s, IndepC (T := T) (f k)) → ∑ k ∈ s, nn k ≤ B

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} [SimpleTraceFormula.LG (ArtinGalois.ArchimedeanStandardDatum.GiN E n)] [SimpleTraceFormula.LG (GfN E n)]
  {l : ArtinGalois.RCt.WeightWithModels E (n + 1)}

def Y3 (u : ArtinGalois.ArchimedeanStandardDatum.GeneralLinearDatum₂ l) (Zs : Submodule ℂ u.d.g.π.E) (L : Level ℂ (GLa E (n + 1))) (i : ℕ) : Submodule ℂ u.M.Y :=
  (Submodule.pi Set.univ fun _ => Zs).comap u.i ⊓
    (⨅ (q : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN E n) × ArtinGalois.ArchimedeanStandardDatum.δN l) (_ : q.1.card ≠ i), LinearMap.ker ((LinearMap.proj q).comp u.i)) ⊓
    ⨅ k : (pulledBackGeneralLinearLevel L).K, LinearMap.ker (u.M.π k.1 - ((pulledBackGeneralLinearLevel L).χ k : ℂ) • LinearMap.id)

def tG (m : Pl E → ℕ) (w : Pl E) (e : Fin (n + 1) → ℤ) : MonoidAlgebra ℂ (GfN E n) :=
  ArithmeticGroupCohomology.dbl ℂ ((UnitaryTraceFormula.e0 E (n + 1)).toMulEquiv.symm.toMonoidHom.comp (localToAdelicGL w)) (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (n + 1) (m w)) (SymplecticTransfer.tμ (n + 1) w e)

def detNormTwistFactor (ex : ℝ) (w : Pl E) (e : Fin (n + 1) → ℤ) : ℂ := (((SymplecticTransfer.qv w : ℝ) ^ (-(ex / 2) * ∑ i, (e i : ℝ)) : ℝ) : ℂ)

def Y3x (u : ArtinGalois.ArchimedeanStandardDatum.GeneralLinearDatum₂ l) (Zs : Submodule ℂ u.d.g.π.E) (L : Level ℂ (GLa E (n + 1))) (p : ℕ) (m : Pl E → ℕ)
    (x : Pl E → Fin (n + 1) → ℂˣ) (i : ℕ) : Submodule ℂ u.M.Y :=
  Y3 u Zs L i ⊓ ⨅ (w : Pl E) (_ : Above p w) (e : Fin (n + 1) → ℤ) (_ : Monotone e),
    Module.End.maxGenEigenspace (u.M.π.asAlgebraHom (tG m w e)) ((∏ j, ((x w j ^ e j : ℂˣ) : ℂ)) * detNormTwistFactor l.ex w e)

end defs

structure BettiBoundHypotheses {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} (wt : (E →+* ℂ) → Fin (n + 1) → ℤ) {V : Type}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GLq E (n + 1)) V) (p : ℕ) (m : Pl E → ℕ) (S : Finset (Pl E))
    {T : Type} [CommRing T] [Algebra ℂ T] (a : (principalCongruenceLevel₄ E (n + 1) m).Act T) (θ : T →ₐ[ℂ] ℂ) (Pi : AutomorphicRepresentationsGL.Cusp E (Fin (n + 1)))
    (v : AbsoluteValue ℂ ℝ) (x : Pl E → Fin (n + 1) → ℂˣ) : Prop where
  prime : p.Prime
  mp : ∀ w, ¬ Above p w → m w = 0
  isWt : ArtinGalois.RCt.IsWt wt ρ
  piWt : Pi.Wt wt
  eig : ArtinGalois.RCt.LocEig a θ Pi
  pS : ∀ w, Above p w → w ∈ S
  sph : ∀ w ∉ S, ∀ j ∈ Finset.Icc 1 (n + 1), ∃ t, ArtinGalois.RCt.IsSphericalHeckeOperatorGL a w j t
  existsOpSubMemIdeal : ∀ w, Above p w → ∀ e : Fin (n + 1) → ℤ, Monotone e → ∃ t, a.op t - ut (n + 1) m w e ∈ (principalCongruenceLevel₄ E (n + 1) m).ideal
  torusOperator_value : ∀ w, Above p w → ∀ e : Fin (n + 1) → ℤ, Monotone e → ∀ t,
    a.op t - ut (n + 1) m w e ∈ (principalCongruenceLevel₄ E (n + 1) m).ideal → θ t = ∏ i, ((x w i ^ e i : ℂˣ) : ℂ)
  nonarch : IsNonarchimedean v
  mono : ∀ w, Above p w → StrictMono fun i => v (x w i : ℂ)

structure BModel {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {n : ℕ} [SimpleTraceFormula.LG (ArtinGalois.ArchimedeanStandardDatum.GiN E n)] [SimpleTraceFormula.LG (GfN E n)]
    (wt : (E →+* ℂ) → Fin (n + 1) → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GLq E (n + 1)) V)
    (m : Pl E → ℕ) {T : Type} [CommRing T] [Algebra ℂ T] (a : (principalCongruenceLevel₄ E (n + 1) m).Act T) (Pi : AutomorphicRepresentationsGL.Cusp E (Fin (n + 1))) :
    Type 1 where
  l : ArtinGalois.RCt.WeightWithModels E (n + 1)
  la : l.a = wt
  u : ArtinGalois.ArchimedeanStandardDatum.GeneralLinearDatum₂ l
  W : GLq E (n + 1) →* Matrix l.δ l.δ ℂ
  hW : ∀ γ, W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)
  e : V ≃ₗ[ℂ] (l.δ → ℂ)
  he : ∀ γ y, e (ρ γ y) = (W γ).mulVec (e y)
  Zs : Submodule ℂ u.d.g.π.E
  cor : u.d.cor Zs (Pi.twAbs (l.ex / 2))
  a' : (pulledBackGeneralLinearLevel (principalCongruenceLevel₄ E (n + 1) m)).Act T
  ha' : ∀ t g, (a'.op t).coeff g = (a.op t).coeff (eN E n g) *
    ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((1, eN E n g) : AutomorphicRepresentationsGL.GA E (Fin (n + 1)))) ^ (-l.ex / 2) : ℝ) : ℂ)

def BettiModelExists : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (n : ℕ) (wt : (E →+* ℂ) → Fin (n + 1) → ℤ)
  (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GLq E (n + 1)) V) (p : ℕ) (m : Pl E → ℕ)
  (S : Finset (Pl E)) (T : Type) [CommRing T] [Algebra ℂ T] (a : (principalCongruenceLevel₄ E (n + 1) m).Act T) (θ : T →ₐ[ℂ] ℂ)
  (Pi : AutomorphicRepresentationsGL.Cusp E (Fin (n + 1))) (v : AbsoluteValue ℂ ℝ) (x : Pl E → Fin (n + 1) → ℂˣ),
  BettiBoundHypotheses wt ρ p m S a θ Pi v x → ∃ (_ : SimpleTraceFormula.LG (ArtinGalois.ArchimedeanStandardDatum.GiN E n)) (_ : SimpleTraceFormula.LG (GfN E n)), Nonempty (BModel wt ρ m a Pi)

def BettiEigenspaceDoubling : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (n : ℕ) [SimpleTraceFormula.LG (ArtinGalois.ArchimedeanStandardDatum.GiN E n)]
  [SimpleTraceFormula.LG (GfN E n)] (wt : (E →+* ℂ) → Fin (n + 1) → ℤ) (V : Type) [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GLq E (n + 1)) V) (p : ℕ) (m : Pl E → ℕ) (S : Finset (Pl E)) (T : Type) [CommRing T]
  [Algebra ℂ T] (a : (principalCongruenceLevel₄ E (n + 1) m).Act T) (θ : T →ₐ[ℂ] ℂ) (Pi : AutomorphicRepresentationsGL.Cusp E (Fin (n + 1))) (v : AbsoluteValue ℂ ℝ)
  (x : Pl E → Fin (n + 1) → ℂˣ) (B : ℕ), BettiBoundHypotheses wt ρ p m S a θ Pi v x → ∀ M : BModel wt ρ m a Pi,
  GeneralisedEigenspaceBound (fun k => latticeCoefficientCohomology M.u.w M.u.Γ M.a' k) θ (2 * B) → GeneralisedEigenspaceBound (fun k => coefficientCohomology a ρ (rationalToAdelicGL₅ E (n + 1)) k) θ B

def BettiHarmonicHecke : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (n : ℕ) [SimpleTraceFormula.LG (ArtinGalois.ArchimedeanStandardDatum.GiN E n)]
  [SimpleTraceFormula.LG (GfN E n)] (wt : (E →+* ℂ) → Fin (n + 1) → ℤ) (V : Type) [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GLq E (n + 1)) V) (p : ℕ) (m : Pl E → ℕ) (S : Finset (Pl E)) (T : Type) [CommRing T]
  [Algebra ℂ T] (a : (principalCongruenceLevel₄ E (n + 1) m).Act T) (θ : T →ₐ[ℂ] ℂ) (Pi : AutomorphicRepresentationsGL.Cusp E (Fin (n + 1))) (v : AbsoluteValue ℂ ℝ)
  (x : Pl E → Fin (n + 1) → ℂˣ), BettiBoundHypotheses wt ρ p m S a θ Pi v x → ∀ (M : BModel wt ρ m a Pi) (k nn : ℕ)
  (f : Fin nn → latticeCoefficientCohomology M.u.w M.u.Γ M.a' k), (∀ i, f i ∈ gEig (latticeCoefficientCohomology M.u.w M.u.Γ M.a' k) θ) → IndepC (T := T) f →
  ∃ g : Fin nn → M.u.M.Y, (∀ i, g i ∈ Y3x M.u M.Zs (principalCongruenceLevel₄ E (n + 1) m) p m x k) ∧ LinearIndependent ℂ g

def BettiClassBound : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (n : ℕ) [SimpleTraceFormula.LG (ArtinGalois.ArchimedeanStandardDatum.GiN E n)]
  [SimpleTraceFormula.LG (GfN E n)] (wt : (E →+* ℂ) → Fin (n + 1) → ℤ) (V : Type) [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GLq E (n + 1)) V) (p : ℕ) (m : Pl E → ℕ) (S : Finset (Pl E)) (T : Type) [CommRing T]
  [Algebra ℂ T] (a : (principalCongruenceLevel₄ E (n + 1) m).Act T) (θ : T →ₐ[ℂ] ℂ) (Pi : AutomorphicRepresentationsGL.Cusp E (Fin (n + 1))) (v : AbsoluteValue ℂ ℝ)
  (x : Pl E → Fin (n + 1) → ℂˣ), BettiBoundHypotheses wt ρ p m S a θ Pi v x → ∀ (M : BModel wt ρ m a Pi) (s : Finset ℕ) (nn : ℕ → ℕ)
  (g : ∀ k, Fin (nn k) → M.u.M.Y), (∀ k ∈ s, ∀ i, g k i ∈ Y3x M.u M.Zs (principalCongruenceLevel₄ E (n + 1) m) p m x k) →
  (∀ k ∈ s, LinearIndependent ℂ (g k)) → ∑ k ∈ s, nn k ≤ 2 ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) * (n + 1))

def BettiOf : Prop := BettiModelExists → BettiEigenspaceDoubling → BettiHarmonicHecke → BettiClassBound → Betti

end ThetaMeasures
