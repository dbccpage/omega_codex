import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WeightsAndLevels
set_option autoImplicit false
open scoped NumberField
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL)
set_option linter.unusedSectionVars false
noncomputable section
namespace ThetaMeasures

section places
variable {E : CharactersWithLocalConditions.Fld} [NumberField E]

def Above (p : ℕ) (w : Pl E) : Prop := ((p : 𝓞 E) ∈ w.asIdeal)

variable (E) in
abbrev principalCongruenceLevel₄ (N : ℕ) (m : Pl E → ℕ) : Level ℂ (GLa E N) := AutomorphicCohomology.principalLevel₂ N m

def ut (N : ℕ) (m : Pl E → ℕ) (w : Pl E) (e : Fin N → ℤ) : MonoidAlgebra ℂ (GLa E N) :=
  ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL w) (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N (m w)) (SymplecticTransfer.tμ N w e)

end places

section eig
variable {T : Type} [CommRing T] [Algebra ℂ T]

def gEig (M : Type) [AddCommGroup M] [Module T M] (θ : T →ₐ[ℂ] ℂ) : Set M :=
  {x | ∀ t : T, ∃ n : ℕ, (t - algebraMap ℂ T (θ t)) ^ n • x = 0}

def IndepC {M : Type} [AddCommGroup M] [Module T M] {n : ℕ} (f : Fin n → M) : Prop :=
  ∀ c : Fin n → ℂ, ∑ i, algebraMap ℂ T (c i) • f i = 0 → ∀ i, c i = 0

end eig

section local_
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} {P : Finset (Pl E)}

variable (E N P) in
abbrev LocalGLProduct₂ : Type := ∀ w : P, GL (Fin N) (Fv E w.1)

variable (N P) in
def PrincipalCongruenceProduct (r : P → ℕ) : Subgroup (LocalGLProduct₂ E N P) := Subgroup.pi Set.univ fun w => UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w.1 N (r w)

def levelInvariants {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (LocalGLProduct₂ E N P) V) (J : Subgroup (LocalGLProduct₂ E N P)) :
    Submodule ℂ V :=
  ⨅ g : J, LinearMap.ker (π g.1 - 1)

def hk {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (LocalGLProduct₂ E N P) V) (J : Subgroup (LocalGLProduct₂ E N P))
    (g : LocalGLProduct₂ E N P) : Module.End ℂ V :=
  π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) J g)

variable (N P) in
def tP (e : P → Fin N → ℤ) : LocalGLProduct₂ E N P := fun w => SymplecticTransfer.tμ N w.1 (e w)

end local_
end ThetaMeasures
