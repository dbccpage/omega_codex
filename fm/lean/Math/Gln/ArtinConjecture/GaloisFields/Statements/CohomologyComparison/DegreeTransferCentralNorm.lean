import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeIrreducibilityTrace
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam
open ArtinGalois.CohomologicalHeckeSystems
def DegTr : Prop := ∀ {B : Base} (D : Datum B) (lam : RegularWeightTuple D) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin D.N) D.K) V), ArtinGalois.CuspidalCohomologyInputs.SigOfV D lam σ →
  ∀ U Uw S (g : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ), g.n = D.N → ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw S → ArtinGalois.Aut.Sph g.φ →
    (∀ w ∉ S, RamanujanSelberg.Sat w g.φ (A w)) →
    ∀ (i : ℕ) (z : HcV D U σ i), z ∈ GeneralisedHeckeEigenspace₂ D U σ S A i → z ≠ 0 →
      ∃ L : HcV D U σ i →ₗ[ℂ] HcV D U σ D.β, L z ≠ 0 ∧ (∀ x ∈ GeneralisedHeckeEigenspace₂ D U σ S A i, L x ∈ GeneralisedHeckeEigenspace₂ D U σ S A D.β) ∧
        ∀ (t : FiniteAdelicGL₁₁ D) (ψ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)),
          (∀ w ∉ S, ∃ h ∈ Uw w, h.val = comp D t w) → IsDoubleCosetHeckeOperator₃ D U σ t ψ →
          ∀ x ∈ GeneralisedHeckeEigenspace₂ D U σ S A i, CohomologyEndomorphism₂ D U σ ψ i x ∈ GeneralisedHeckeEigenspace₂ D U σ S A i ∧ L (CohomologyEndomorphism₂ D U σ ψ i x) = CohomologyEndomorphism₂ D U σ ψ D.β (L x)
def CenNorm : Prop := ∀ {B : Base} (D : Datum B) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin D.N) D.K) V), ArtinGalois.CuspidalCohomologyInputs.SigOfV D (basic D) σ →
  ∀ U Uw S (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (i : ℕ), ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw S → (∀ w ∉ S, (A w).card = D.N) →
    GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥ → ∀ w ∉ S, ‖(A w).prod‖ = 1
def PtCuspN4 : Prop := DegTr → CenNorm → PtCuspN3
end ArtinGalois.Fam
