import Gln.ArtinConjecture.GaloisFields.Statements.Occurrence.SomeDegree
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.CuspidalOccurrence
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs

def PiOf {B : Base} (D : Datum B) (φ : RamanujanSelberg.G D.K D.N → ℂ) (Pi : AutomorphicRepresentationsGL.Cusp D.K (Fin D.N)) : Prop :=
  Pi.Unitary ∧ ∀ v a, RamanujanSelberg.Sat v φ a → RamanujanSelberg.satR Pi v = a ∧ ∃ α, AutomorphicRepresentationsGL.HeckeM (Pi.loc v) α ∧ AutomorphicRepresentationsGL.ms α = a

def CuspFormWeightCompatibility : Prop := ∀ {B : Base} (D : Datum B) (lam : RegularWeightTuple D) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin D.N) D.K) V) (wt : (D.K →+* ℂ) → Fin D.N → ℤ), SigOfV D lam σ → ArtinGalois.RCt.IsWt wt σ →
  ∀ (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N) (Pi : AutomorphicRepresentationsGL.Cusp D.K (Fin D.N)), Sph f.φ → HasWt lam (hn ▸ f.φ) →
  PiOf D (hn ▸ f.φ) Pi → Pi.Wt wt

def FixLoc : Prop := ∀ {B : Base} (D : Datum B) U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N)
  (Pi : AutomorphicRepresentationsGL.Cusp D.K (Fin D.N)), Lev D U Uw S → Sph f.φ → (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → PiOf D (hn ▸ f.φ) Pi →
  (∃ ψ ∈ SatakeSpan (hn ▸ f.φ), ψ ≠ 0 ∧ ∀ u ∈ U, ∀ h g, IsFinPartA D u h → ψ (g * h) = ψ g) →
  ∀ w : RamanujanSelberg.Pl D.K, ∃ y : (Pi.loc w).Y, y ≠ 0 ∧ (∀ z ∈ Uw w, (Pi.loc w).π z y = y) ∧
    (w ∉ S → ∀ j : ℕ, 1 ≤ j → j ≤ D.N →
      (Pi.loc w).π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (SymplecticTransfer.IntegralGLSubgroup w (Fin D.N)) (UnitaryTraceFormula.tk w D.N j)) y = ev D w j (A w) • y)

def OccurrenceOfLocalFixedVectors : Prop := CoefficientModuleIsAlgebraic → CuspFormWeightCompatibility → FixLoc → OccurrenceInSomeDegree

end ArtinGalois.CuspidalOccurrence

namespace ArtinGalois.CuspidalOccurrence
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
def FixLocX : Prop := ∀ {B : Base} (D : Datum B) U Uw S (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N)
  (σw : ∀ w : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N), Lev D U Uw S → Sph f.φ → (∀ w, Loc w (hn ▸ f.φ) (σw w)) →
  (∃ ψ ∈ SatakeSpan (hn ▸ f.φ), ψ ≠ 0 ∧ ∀ u ∈ U, ∀ h g, IsFinPartA D u h → ψ (g * h) = ψ g) → ∀ w, Fix (σw w) (Uw w) ≠ ⊥
def OccurrenceOfSomeDegree : Prop := OccurrenceInSomeDegree → OccurrenceForSatakeEquivalentForm → LocEx → FixLocX → OccurrenceInDegreeBeta
end ArtinGalois.CuspidalOccurrence
