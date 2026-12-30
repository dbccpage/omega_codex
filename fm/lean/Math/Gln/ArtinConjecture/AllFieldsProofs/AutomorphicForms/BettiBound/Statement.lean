import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BettiBound.Defs
set_option autoImplicit false
open scoped NumberField
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL)
set_option linter.unusedSectionVars false
noncomputable section
namespace ThetaMeasures

def Line : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (N : ℕ) (P : Finset (Pl E)) (r : P → ℕ) (V : Type) [AddCommGroup V]
  [Module ℂ V] (π : Representation ℂ (LocalGLProduct₂ E N P) V) (v : AbsoluteValue ℂ ℝ) (x : P → Fin N → ℂˣ),
  FiniteDimensional ℂ (levelInvariants π (PrincipalCongruenceProduct N P r)) →
  (∀ W : Submodule ℂ V, W ≤ levelInvariants π (PrincipalCongruenceProduct N P r) → (∀ g, ∀ m ∈ W, hk π (PrincipalCongruenceProduct N P r) g m ∈ W) →
    W = ⊥ ∨ W = levelInvariants π (PrincipalCongruenceProduct N P r)) →
  IsNonarchimedean v →
  (∀ w, StrictMono fun i => v (x w i : ℂ)) →
  Module.finrank ℂ ↥(levelInvariants π (PrincipalCongruenceProduct N P r) ⊓ ⨅ (e : P → Fin N → ℤ) (_ : ∀ w, Monotone (e w)),
    Module.End.maxGenEigenspace (hk π (PrincipalCongruenceProduct N P r) (tP N P e)) (∏ w, ∏ i, ((x w i ^ e w i : ℂˣ) : ℂ))) ≤ 1

def Betti : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (N : ℕ) (wt : (E →+* ℂ) → Fin N → ℤ) (V : Type)
  [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GLq E N) V) (p : ℕ) (m : Pl E → ℕ) (S : Finset (Pl E)) (T : Type) [CommRing T]
  [Algebra ℂ T] (a : (principalCongruenceLevel₄ E N m).Act T) (θ : T →ₐ[ℂ] ℂ) (Pi : AutomorphicRepresentationsGL.Cusp E (Fin N)) (v : AbsoluteValue ℂ ℝ)
  (x : Pl E → Fin N → ℂˣ),
  p.Prime → (∀ w, ¬ Above p w → m w = 0) → 0 < N → ArtinGalois.RCt.IsWt wt ρ → Pi.Wt wt → ArtinGalois.RCt.LocEig a θ Pi → (∀ w, Above p w → w ∈ S) →
  (∀ w ∉ S, ∀ j ∈ Finset.Icc 1 N, ∃ t, ArtinGalois.RCt.IsSphericalHeckeOperatorGL a w j t) →
  (∀ w, Above p w → ∀ e : Fin N → ℤ, Monotone e → ∃ t, a.op t - ut N m w e ∈ (principalCongruenceLevel₄ E N m).ideal) →
  (∀ w, Above p w → ∀ e : Fin N → ℤ, Monotone e → ∀ t, a.op t - ut N m w e ∈ (principalCongruenceLevel₄ E N m).ideal →
    θ t = ∏ i, ((x w i ^ e i : ℂˣ) : ℂ)) →
  IsNonarchimedean v →
  (∀ w, Above p w → StrictMono fun i => v (x w i : ℂ)) →
  ∀ (s : Finset ℕ) (n : ℕ → ℕ) (f : ∀ k, Fin (n k) → AutomorphicCohomology.coefficientCohomology a ρ (rationalToAdelicGL₅ E N) k),
    (∀ k ∈ s, ∀ i, f k i ∈ gEig (AutomorphicCohomology.coefficientCohomology a ρ (rationalToAdelicGL₅ E N) k) θ) → (∀ k ∈ s, IndepC (T := T) (f k)) → ∑ k ∈ s, n k ≤ 2 ^ AutomorphicCohomology.lz E N

end ThetaMeasures
