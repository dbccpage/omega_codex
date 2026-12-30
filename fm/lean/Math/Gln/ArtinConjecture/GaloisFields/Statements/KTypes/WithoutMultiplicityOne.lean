import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.WithMultiplicityOne
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
def PiParN : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)
  (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N), Lev D U Uw S → Sph f.φ → UnitaryTraceFormula.RegAlg f →
  (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) → ∀ ν, IsTopDualWeight D j ρi ν →
  ∀ (e : RamanujanSelberg.G D.K D.N ≃ₜ* RamanujanSelberg.GK D.K D.N) (Pi : AutomorphicRepresentationsGL.Cusp D.K (Fin D.N)), RamanujanSelberg.IsAdelicModelComparison e → Pi.Unitary →
    ArtinGalois.AutomorphyLiftingGlobalData.Rel e (hn ▸ f.φ) Pi → ∀ w : AutomorphicRepresentationsGL.CP D.K, ∃ (k : Fin D.N → ℤ) (u : Fin D.N → ℂ),
      Pi.parC w = Finset.univ.val.map (fun a => (k a, u a)) ∧ (∀ a, (u a).re = 0) ∧
      Finset.univ.val.map k = Finset.univ.val.map (fun a => if Phi D j (AutomorphicRepresentationsGL.coE w) then (SumPositiveRoots D + ν) (AutomorphicRepresentationsGL.coE w) a
        else -((SumPositiveRoots D + ν) (cj D (AutomorphicRepresentationsGL.coE w)) a))
def PiFrobOf3 : Prop := PiMod → PiParN → PiInf → PiFrob
def KTypeInjectiveStatement : Prop := CochainMapInjective
def CochLowB : Prop := CochLow
end ArtinGalois.HarmonicFormComparison
