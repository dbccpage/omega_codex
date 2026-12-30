import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Statements.Part06

noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open scoped PadicComplex
namespace ProPGrothendieck.GrothendieckReductions.S
open HilbertEigenformVarieties (Qb ComplexAutomorphismsOver Fix Fr ValuationLiesOverPrime residueFieldSize₂ IntegersInComplex To AutomorphismCondition₂ InertiaFixesTwoPowerTorsion)
def SY0 : Prop := ∀ (p : ℕ) [Fact p.Prime] [Fact (¬ IsUnit (p : 𝓞_ℂ_[p]))] (K : Subfield (PadicAlgCl p)) [NumberField K] [IsTotallyReal K] r (κ : ℂ ≃+* PadicAlgCl p)
  (F : IntermediateField ℚ Qb) [NumberField F] [IsTotallyReal F] (s : ComplexAutomorphismsOver F →* PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (e : Qb →+* ℂ_[p]), p ≠ 2 →
  (∀ g : PadicAlgCl p ≃+* PadicAlgCl p, ∀ y ∈ K, ‖g y‖ = ‖y‖) → Rq (K := K) r → Pc r → Ht r → (∀ σ x, s σ (κ x) = κ (σ x)) → (∀ x, e x = algebraMap _ _ (κ x)) →
  (∀ x, x ∈ F ↔ κ x ∈ K) → Sy e (r.comp s)
def OfC : Prop := (SY0 → MB → RS → KF → XA → IS → VarietyOfPlaneOverNumberField) ∧ (TR → KF → XA → IS → OfM)
end ProPGrothendieck.GrothendieckReductions.S
