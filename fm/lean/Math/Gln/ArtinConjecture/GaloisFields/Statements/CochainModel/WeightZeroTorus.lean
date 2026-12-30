import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.GaloisHeckeAction
import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.SignInCoordinates
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B)
def T0 : Submodule ℂ ((D.K →+* ℂ) → Fin D.N → ℂ) :=
  LinearMap.ker (LinearMap.pi fun ι : D.K →+* ℂ =>
    LinearMap.proj (R := ℂ) (φ := fun _ : D.K →+* ℂ => Fin D.N → ℂ) (cj D ι) +
    LinearMap.proj (R := ℂ) (φ := fun _ : D.K →+* ℂ => Fin D.N → ℂ) ι)
def galoisRestrictionToField (g : DworkFamily.St.AbsGaloisRat) : D.K →+* D.K :=
  Classical.epsilon (fun gK : D.K →+* D.K => ∀ x : D.K, ((gK x : D.K) : DworkFamily.St.Qb) = g (x : DworkFamily.St.Qb))
def GaloisActionOnTorusAlgebra (gK : D.K →+* D.K) : T0 D →ₗ[ℂ] T0 D :=
  (LinearMap.funLeft ℂ (Fin D.N → ℂ) (fun ι : D.K →+* ℂ => ι.comp gK)).restrict (fun t ht => by
    simp only [T0, LinearMap.mem_ker, funext_iff, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.proj_apply,
      Pi.zero_apply] at ht ⊢
    intro ι
    exact ht (ι.comp gK))
abbrev WeightZeroTorusDual : Type := Module.Dual ℂ (T0 D)
def torusDualRightAction (g : DworkFamily.St.AbsGaloisRat) : WeightZeroTorusDual D →ₗ[ℂ] WeightZeroTorusDual D := Module.Dual.transpose (R := ℂ) (GaloisActionOnTorusAlgebra D (galoisRestrictionToField D g))
end ArtinGalois.HarmonicFormComparison

namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
def CBa : Prop := ArtinGalois.TorusSignCoordinates.SignT0 → ∀ {B : Base} (D : Datum B), IsGalois D.F D.K →
  (∀ g h, GalK D g → GalK D h → torusDualRightAction D (g * h) = torusDualRightAction D h ∘ₗ torusDualRightAction D g) ∧
  (∀ g ∈ DworkFamily.St.Gal D.K, torusDualRightAction D g = LinearMap.id) ∧ ∀ v : WeightZeroTorusDual D, (∀ g, GalK D g → torusDualRightAction D g v = v) → v = 0
def CBm : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B), IsGalois D.F D.K →
  ∀ (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin D.N) D.K) V) (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V),
    ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N), Lev D U Uw S → Sph f.φ → UnitaryTraceFormula.RegAlg f → IsInv (D := D) (hn ▸ f.φ) →
  (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) →
  ∃ κ : Alt D V (D.β + 1) →ₗ[ℂ] WeightZeroTorusDual D ⊗[ℂ] Alt D V D.β,
    Set.InjOn κ (Coch D j ρi U (hn ▸ f.φ) (D.β + 1)) ∧
    (∀ ω ∈ Coch D j ρi U (hn ▸ f.φ) (D.β + 1),
      κ ω ∈ LinearMap.range (LinearMap.lTensor (WeightZeroTorusDual D) (Coch D j ρi U (hn ▸ f.φ) D.β).subtype)) ∧
    (∀ (t : FiniteAdelicGL₁₁ D) (T1 : Alt D V (D.β + 1) →ₗ[ℂ] Alt D V (D.β + 1)) (T0' : Alt D V D.β →ₗ[ℂ] Alt D V D.β),
      (∀ ω ∈ Coch D j ρi U (hn ▸ f.φ) (D.β + 1), IsHeckeImageCochain D U t ω (T1 ω)) →
      (∀ ω ∈ Coch D j ρi U (hn ▸ f.φ) D.β, IsHeckeImageCochain D U t ω (T0' ω)) →
      ∀ ω ∈ Coch D j ρi U (hn ▸ f.φ) (D.β + 1), κ (T1 ω) = LinearMap.lTensor (WeightZeroTorusDual D) T0' (κ ω)) ∧
    ∀ (g : DworkFamily.St.AbsGaloisRat) α Ah J ψ, IsGamDat D U σ g α Ah J ψ → ∀ gK a, IsGamA D g gK Ah a →
      ∀ ω ∈ Coch D j ρi U (hn ▸ f.φ) (D.β + 1),
        κ (GaloisActionOnCochains D (D.β + 1) gK (AhA D g a) J ω) = TensorProduct.map (torusDualRightAction D g) (GaloisActionOnCochains D D.β gK (AhA D g a) J) (κ ω)
def CochainBasisOfTorusAndRootParts : Prop := ArtinGalois.TorusSignCoordinates.SignT0 → CBa → CBm → CochB1
end ArtinGalois.HarmonicFormComparison
