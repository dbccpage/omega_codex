import Gln.Functoriality.SmallRank.Statements.FontaineMazur.RegularHodgeTateWeights
import Gln.Functoriality.SmallRank.Statements.SerreConjecture.AlgebraicClosureLargePrimes
open scoped NumberField Matrix Pointwise
open NumberField IsDedekindDomain Filter
noncomputable section
namespace TotallyRealModularity.ResiduallyIrreducible.ResiduallyIrreducibleStatements
section FM
open DworkFamily.St AutomorphyLifting.LiftingStatements TotallyRealModularity.G.FontaineMazurStatements
variable {p : ℕ} [Fact p.Prime]
def IrrCyc (F : Fld) (rb : AbsGaloisRat → GL (Fin 2) (ladicResidueField p)) : Prop := ∀ v : Fin 2 → ladicResidueField p, v ≠ 0 →
  ∃ g ∈ Gal F ⊓ Gal (cyc p), ∀ c : ladicResidueField p, (rb g).val *ᵥ v ≠ c • v
def FontaineMazurIrredFiniteInertia : Prop := ∀ (p : ℕ) [Fact p.Prime] (w : ℤ) (μ : (Qb →+* Ql p) → Multiset ℤ) (F : Fld) [NumberField F]
  [IsTotallyReal F] (ι : Ql p ≃+* ℂ) (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)), 24 < p → IsGeometricOfWeights w μ F r → IrrCyc F (red r) →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (r '' (Ine P ⊓ Gal F : Subgroup AbsGaloisRat)).Finite) → IsModularOfWeight w μ F ι (gen r)
def FontaineMazurIrredLargePrime : Prop := ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (w : ℤ) (μ : (Qb →+* Ql p) → Multiset ℤ) (F : Fld) [NumberField F]
  [IsTotallyReal F] (ι : Ql p ≃+* ℂ) (r : AbsGaloisRat → GL (Fin 2) (LadicAlgClValuationRing p)), C < p → 4 < F.relfinrank (F ⊔ cyc p) → IsGeometricOfWeights w μ F r →
  IrrCyc F (red r) → IsModularOfWeight w μ F ι (gen r)
end FM
def SerreIrr : Prop := ∃ C : ℕ, ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (p : ℕ) [Fact p.Prime]
  (r : Γ F →* GL (Fin 2) (PadicAlgClResidueField₂ p)) (ι : PadicAlgCl p ≃+* ℂ), C < p → 4 < Module.finrank F (CyclotomicField p F) →
  IsOpen (r.ker : Set (Γ F)) → TotOdd r →
  (∀ v : Fin 2 → PadicAlgClResidueField₂ p, v ≠ 0 → ∃ σ : Γ F, (∀ ζ : AlgebraicClosure F, ζ ^ p = 1 → σ ζ = ζ) ∧ ∀ c : PadicAlgClResidueField₂ p, (r σ).val *ᵥ v ≠ c • v) →
  ∃ φ : GT.G F → ℂ, IsWeightTwoCuspFormWithCharacter φ ∧ ∀ᶠ v in cofinite, ∃ c : PadicAlgClValuationRing p, IsSphericalHeckeEigenvector φ v (ι c) ∧
    ∀ Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v, IsLocalRing.residue (PadicAlgClValuationRing p) c = (r Φ.σ).val.trace
end TotallyRealModularity.ResiduallyIrreducible.ResiduallyIrreducibleStatements
