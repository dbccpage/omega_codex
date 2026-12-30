import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ClassMap
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
def CochainModelHeckeStable : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B), IsGalois D.F D.K →
  ∀ (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin D.N) D.K) V) (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V),
    ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N), Lev D U Uw S → Sph f.φ → UnitaryTraceFormula.RegAlg f → IsInv (D := D) (hn ▸ f.φ) →
  (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) →
  ∀ (t : FiniteAdelicGL₁₁ D) (i : ℕ) (ω ω' : Alt D V i), ω ∈ Coch D j ρi U (hn ▸ f.φ) i → IsHeckeImageCochain D U t ω ω' →
    ω' ∈ Coch D j ρi U (hn ▸ f.φ) i
def ResGam : Prop := ∀ {B : Base} (D : Datum B), IsGalois D.F D.K → ∀ (j : DworkFamily.St.Qb →+* ℂ) (U : Subgroup (FiniteAdelicGL₁₁ D)) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V) (g : DworkFamily.St.AbsGaloisRat) α Ah J ψ,
  IsGamDat D U σ g α Ah J ψ → ∀ gK a, IsGamA D g gK Ah a →
  ∃ ε : ℂ, ∀ (k : ℕ) (ω : Alt D V (D.β + k)) (t : Fin k → T0 D),
    res D j k (GaloisActionOnCochains D (D.β + k) gK (AhA D g a) J ω) t =
      ε • fun x => J (res D j k ω (fun m => GaloisActionOnTorusAlgebra D gK (t m)) (AhA D g a x))
def CochainModelOfHeckeStable : Prop := CochainMapInjective → CochainMapSurjective → CochainsGaloisStable → CochainModelHeckeStable → ResGam → CBm
end ArtinGalois.HarmonicFormComparison
