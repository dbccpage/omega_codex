import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.WeightZeroTorus
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B)
def PositiveRootIndex₂ (j : DworkFamily.St.Qb →+* ℂ) : Type := {p : (D.K →+* ℂ) × Fin D.N × Fin D.N // Phi D j p.1 ∧ p.2.1 < p.2.2}
instance (j : DworkFamily.St.Qb →+* ℂ) : Fintype (PositiveRootIndex₂ D j) := by unfold PositiveRootIndex₂; infer_instance
def rv (j : DworkFamily.St.Qb →+* ℂ) (p : PositiveRootIndex₂ D j) : ComplexLieAlgebraCoordinates D := fun ι =>
  if ι = p.1.1 then Matrix.single p.1.2.1 p.1.2.2 (1 : ℂ)
  else if ι = cj D p.1.1 then - Matrix.single p.1.2.1 p.1.2.2 (1 : ℂ) else 0
def positiveRootVector (j : DworkFamily.St.Qb →+* ℂ) : Fin D.β → ComplexLieAlgebraCoordinates D := fun m =>
  if h : Nonempty (Fin D.β ≃ PositiveRootIndex₂ D j) then rv D j (h.some m) else 0
def dg (t : T0 D) : ComplexLieAlgebraCoordinates D := fun ι => Matrix.diagonal ((t : (D.K →+* ℂ) → Fin D.N → ℂ) ι)
def res (j : DworkFamily.St.Qb →+* ℂ) {V : Type} [AddCommGroup V] [Module ℂ V] (k : ℕ) (ω : Alt D V (D.β + k))
    (t : Fin k → T0 D) : RamanujanSelberg.G D.K D.N → V :=
  ω (Fin.append (positiveRootVector D j) (fun m => dg D (t m)))
end ArtinGalois.HarmonicFormComparison

namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
def CochainMapInjective : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N), Lev D U Uw S → Sph f.φ → UnitaryTraceFormula.RegAlg f →
  (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) →
  ∀ k, k ≤ 1 → ∀ ω ∈ Coch D j ρi U (hn ▸ f.φ) (D.β + k), (∀ t, res D j k ω t = 0) → ω = 0
def CochainMapSurjective : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N), Lev D U Uw S → Sph f.φ → UnitaryTraceFormula.RegAlg f →
  (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) →
  ∀ ω ∈ Coch D j ρi U (hn ▸ f.φ) (D.β + 1), ∀ t : T0 D,
    ∃ ω' ∈ Coch D j ρi U (hn ▸ f.φ) D.β, res D j 0 ω' Fin.elim0 = res D j 1 ω (fun _ => t)
end ArtinGalois.HarmonicFormComparison
