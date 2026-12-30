import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.ClassMap
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
def CuspSpaceGaloisStable : Prop := ∀ {B : Base} (D : Datum B) (U : Subgroup (FiniteAdelicGL₁₁ D)) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin D.N) D.K) V) (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N), Sph f.φ → IsInv (D := D) (hn ▸ f.φ) →
  ∀ (g : DworkFamily.St.AbsGaloisRat) α Ah J ψ, IsGamDat D U σ g α Ah J ψ → ∀ gK a, IsGamA D g gK Ah a →
  ∀ χ ∈ SatakeSpan (hn ▸ f.φ), (fun x => χ (AhA D g a x)) ∈ SatakeSpan (hn ▸ f.φ)
def RhoGam : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (U : Subgroup (FiniteAdelicGL₁₁ D)) {V : Type} [AddCommGroup V]
  [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V) (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V),
  IsArchimedeanExtension D j σ ρi → ∀ (g : DworkFamily.St.AbsGaloisRat) α Ah J ψ, IsGamDat D U σ g α Ah J ψ → ∀ gK a, IsGamA D g gK Ah a →
  ∀ k v, J (ρi (fun ι => k (ι.comp gK)) v) = ρi k (J v)
def InfGam : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (U : Subgroup (FiniteAdelicGL₁₁ D)) {V : Type} [AddCommGroup V]
  [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V) (g : DworkFamily.St.AbsGaloisRat) α Ah J ψ, IsGamDat D U σ g α Ah J ψ →
  ∀ gK a, IsGamA D g gK Ah a → ∀ k h, IsInfK D j k h → IsInfK D j (fun ι => k (ι.comp gK)) (AhA D g a h)
def PhiGam : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (g : DworkFamily.St.AbsGaloisRat) (gK : D.K →+* D.K),
  GalK D g → (∀ x : D.K, ((gK x : D.K) : DworkFamily.St.Qb) = g (x : DworkFamily.St.Qb)) → ∀ ι : D.K →+* ℂ,
  (Phi D j (ι.comp gK) ↔ (Phi D j ι ↔ g ∈ DworkFamily.St.Gal B.E))
def CochGOf : Prop := CuspSpaceGaloisStable → RhoGam → InfGam → PhiGam → CochainsGaloisStable
end ArtinGalois.HarmonicFormComparison
