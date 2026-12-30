import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ClassMap
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
def CochainsHeckeStable : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N), Lev D U Uw S → Sph f.φ →
  ∀ (t : FiniteAdelicGL₁₁ D), (∀ w ∉ S, comp D t w = 1) → ∀ i (ω ω' : Alt D V i),
    ω ∈ HorizontalCochains D j ρi U (hn ▸ f.φ) i → ω' ∈ Om D j ρi U i → IsHeckeImageCochain D U t ω ω' → ω' ∈ HorizontalCochains D j ρi U (hn ▸ f.φ) i
def DeRhamComparisonOfHeckeCochains : Prop := NaturalClassMapExists → DeRhamResolution → ChainG → ChainH → HarmonicCochainsAreClosedForms → CochainsGaloisStable → CochLow → CochainsHeckeStable → DeRhamGaloisHeckeComparison
end ArtinGalois.HarmonicFormComparison
