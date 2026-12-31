import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WeightsAndLevels
import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
noncomputable section
namespace ArtinSoluble.X.CuspidalCohomology
open NumberField Filter
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (Rp GLv)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL)
open LocallySymmetricDeRham (IsIsotypicVector OpenLev latticeImage)
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} (P : AutomorphicRepresentationsGL.Cusp E (Fin N)) (H : Rp (GLa E N))

structure IsFin : Prop where
  irr : H.π.IsIrreducible
  smooth : ∀ x, IsOpen {a | H.π a x = x}
  adm : ∀ U : Subgroup (GLa E N), IsOpen (U : Set (GLa E N)) → FiniteDimensional ℂ (Representation.invariants (H.π.comp U.subtype))
  loc : ∀ w, ∃ j : (P.loc w).Y →ₗ[ℂ] H.Y, j ≠ 0 ∧ ∀ g y, j ((P.loc w).π g y) = H.π (localToAdelicGL w g) (j y)

variable {T M : Type} [CommRing T] [Algebra ℂ T] [AddCommGroup M] [Module T M] (s : Pl E → ℕ → T)

def IsEig (x : M) : Prop := ∀ᶠ v in cofinite, ∀ j ∈ Finset.Icc 1 N, ∃ m : ℕ, (s v j - algebraMap ℂ T (UnitaryTraceFormula.ev v N j (RamanujanSelberg.satR P v))) ^ m • x = 0

structure IsCl {L : Level ℂ (GLa E N)} (a : L.Act T) (F : H.Y → M) : Prop where
  bij : Set.BijOn F {y | IsIsotypicVector L H y} {x | IsEig P s x}
  lin : ∀ (c : ℂ) y z, IsIsotypicVector L H y → IsIsotypicVector L H z → F (c • y + z) = algebraMap ℂ T c • F y + F z
  op : ∀ t y, IsIsotypicVector L H y → F (H.π.asAlgebraHom (a.op t) y) = t • F y

end ArtinSoluble.X.CuspidalCohomology
