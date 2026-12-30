import Mathlib
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SiegelEisenstein.DegeneratePrincipalSeries
import Gln.ArtinConjecture.GaloisFields.Statements.UnitaryGroups.AdelicPoints
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.TEisG
open Matrix ArtinGalois.UnitaryWeilRepresentation ArtinGalois.TEis ArtinGalois.UGrp NumberField IsDedekindDomain
open scoped Classical

variable {Kp : Type} [Field Kp] [NumberField Kp]

abbrev QuadraticAdeleRing (d : Kp) : Type := Q (A Kp) (algebraMap Kp (A Kp) d)
abbrev QuadraticExtensionField (d : Kp) : Type := Q Kp d

def cK (d : Kp) : QuadraticExtensionField d ≃+* QuadraticExtensionField d := starRingAut
def cA (d : Kp) : QuadraticAdeleRing d ≃+* QuadraticAdeleRing d := starRingAut

def rationalToAdelicGL₈ (d : Kp) (N : ℕ) : GL (Fin N ⊕ Fin N) (QuadraticExtensionField d) →* GL (Fin N ⊕ Fin N) (QuadraticAdeleRing d) :=
  Units.map (RingHom.mapMatrix (quadraticRingMap (algebraMap Kp (A Kp)) d)).toMonoidHom

def absFin (v : HeightOneSpectrum (𝓞 Kp)) (y : v.adicCompletion Kp) : ℝ :=
  if y = 0 then 0 else (Ideal.absNorm v.asIdeal : ℝ) ^ (WithZero.log (Valued.v y))

def idelicModule (x : A Kp) : ℝ :=
  (∏ w : InfinitePlace Kp, ‖x.1 w‖ ^ w.mult) * ∏ᶠ v : HeightOneSpectrum (𝓞 Kp), absFin v (x.2 v)

def absK (d : Kp) (z : QuadraticAdeleRing d) : ℝ := idelicModule (QuadraticAlgebra.norm z)

def IsAutChar (d : Kp) (χ : (QuadraticAdeleRing d)ˣ →* ℂˣ) : Prop :=
  (∀ x : (QuadraticExtensionField d)ˣ, χ (Units.map (quadraticRingMap (algebraMap Kp (A Kp)) d).toMonoidHom x) = 1) ∧ (∀ u, ‖(χ u : ℂ)‖ = 1) ∧
    Continuous (fun u : (QuadraticAdeleRing d)ˣ => (χ u : ℂ))

def IsSectionG (d : Kp) (N : ℕ) (χ : (QuadraticAdeleRing d)ˣ →* ℂˣ) (s : ℂ) (f : GL (Fin N ⊕ Fin N) (QuadraticAdeleRing d) → ℂ) : Prop :=
  ∀ p g, InP (cA d) p → g ∈ DoubledUnitaryGroup (cA d) N → ∃ u : (QuadraticAdeleRing d)ˣ, u.1 = (levi p).det ∧
    f (p * g) = (χ u : ℂ) * ((absK d u.1 : ℝ) : ℂ) ^ (s + (N : ℂ) / 2) * f g

def RationalSiegelParabolic₂ (d : Kp) (N : ℕ) : Subgroup (DoubledUnitaryGroup (cK d) N) :=
  Subgroup.closure {γ | InP (cK d) γ.1}

abbrev Cosets (d : Kp) (N : ℕ) : Type := Quotient (QuotientGroup.rightRel (RationalSiegelParabolic₂ d N))

def Eis (d : Kp) (N : ℕ) (f : GL (Fin N ⊕ Fin N) (QuadraticAdeleRing d) → ℂ) (g : GL (Fin N ⊕ Fin N) (QuadraticAdeleRing d)) : ℂ :=
  ∑' x : Cosets d N, f (rationalToAdelicGL₈ d N (Quotient.out x).1 * g)

def SiegelEisensteinWellDefined : Prop :=
  ∀ (Kp : Type) [Field Kp] [NumberField Kp] (d : Kp) (N : ℕ) (χ : (QuadraticAdeleRing d)ˣ →* ℂˣ) (s : ℂ)
    (f : GL (Fin N ⊕ Fin N) (QuadraticAdeleRing d) → ℂ), (∀ x : Kp, x * x ≠ d) → IsAutChar d χ → IsSectionG d N χ s f →
      ∀ (p : DoubledUnitaryGroup (cK d) N), p ∈ RationalSiegelParabolic₂ d N → ∀ g, g ∈ DoubledUnitaryGroup (cA d) N → f (rationalToAdelicGL₈ d N p.1 * g) = f g

end ArtinGalois.TEisG
