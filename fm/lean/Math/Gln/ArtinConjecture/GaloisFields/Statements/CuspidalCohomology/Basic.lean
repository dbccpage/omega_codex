import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.HeckeCohomology
import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WeightsAndLevels
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.CuspidalCohomologyInputs
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut
variable {B : Base} (D : Datum B)
def IsCoefficientOfWeight (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin D.N) D.K) V) : Prop := ArtinGalois.RCt.IsWt wt σ
end ArtinGalois.CuspidalCohomologyInputs

namespace ArtinGalois.CuspidalCohomologyInputs
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut
variable {B : Base} (D : Datum B)
def Lev (U : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K)))
    (S : Set (RamanujanSelberg.Pl D.K)) : Prop :=
  IsProd D U Uw ∧ S.Finite ∧ (∀ w ∉ S, Uw w = RamanujanSelberg.KO w D.N) ∧
    (∀ w, IsOpen (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) ∧ IsCompact (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K)))) ∧
    ∃ w, ∀ k ∈ Uw w, ∀ m : ℕ, 0 < m → k ^ m = 1 → k = 1
def IsoSys (Sb : RamanujanSelberg.RealIsobaricSum D.K) (S : Set (RamanujanSelberg.Pl D.K)) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) : Prop :=
  Sb.rank = D.N ∧ (∀ j, Sph (Sb.f j).φ) ∧ ∀ w ∉ S, Sb.HasIsobaricSatakeParameters w (A w)
def EigensystemIsIsobaric : Prop := ∀ (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin D.N) D.K) V), ArtinGalois.RCt.IsWt wt σ →
  ∀ U Uw S (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (i : ℕ), Lev D U Uw S → (∀ w ∉ S, (A w).card = D.N) → GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥ →
    ∃ Sb, IsoSys D Sb S A
def EigensystemIsIsobaricOfParameters : Prop := ArtinGalois.RCt.ParDAll → EigensystemIsIsobaric D
def L1b : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : RamanujanSelberg.Form K) (Sb : RamanujanSelberg.RealIsobaricSum K), Sph f.φ →
  (∀ j, Sph (Sb.f j).φ) → 2 ≤ Sb.r → ¬ ∀ᶠ w in cofinite, ∀ a, RamanujanSelberg.Sat w f.φ a → Sb.HasIsobaricSatakeParameters w a
def AutPermutesSatakeSystems : Prop := ∀ (f : RamanujanSelberg.Form D.K), f.n = D.N → Sph f.φ → UnitaryTraceFormula.RegAlg f →
  ∀ τ : ℂ ≃+* ℂ, ∃ f' : RamanujanSelberg.Form D.K, f'.n = D.N ∧ Sph f'.φ ∧ UnitaryTraceFormula.RegAlg f' ∧
    ∀ᶠ w in cofinite, ∀ a a', RamanujanSelberg.Sat w f.φ a → RamanujanSelberg.Sat w f'.φ a' → ∀ j, τ (ev D w j a) = ev D w j a'
def L1c : Prop := ArtinGalois.RCt.A2i → ArtinGalois.RCt.ParDAll → L1b → AutPermutesSatakeSystems D
def HkS (U : Subgroup (FiniteAdelicGL₁₁ D)) {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
    (S : Set (RamanujanSelberg.Pl D.K)) (i : ℕ) (T : HcV D U σ i →ₗ[ℂ] HcV D U σ i) : Prop :=
  ∃ (t : FiniteAdelicGL₁₁ D) (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)), (∀ w ∉ S, comp D t w = 1) ∧ IsDoubleCosetHeckeOperator₃ D U σ t φ ∧
    T = CohomologyEndomorphism₂ D U σ φ i
def P2c : Prop :=
  ∀ (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin D.N) D.K) V), ArtinGalois.RCt.IsWt wt σ →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N), Lev D U Uw S → Sph f.φ → UnitaryTraceFormula.RegAlg f →
  (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) →
  (∀ i < D.β, GeneralisedHeckeEigenspace₂ D U σ S A i = ⊥) ∧ (∀ d, DimFix D Uw (hn ▸ f.φ) d → Module.finrank ℂ (GeneralisedHeckeEigenspace₂ D U σ S A D.β) = d) ∧
  ∀ W : Submodule ℂ (HcV D U σ D.β), W ≤ GeneralisedHeckeEigenspace₂ D U σ S A D.β →
    (∀ T, HkS D U σ S D.β T → ∀ x ∈ W, T x ∈ W) → W = ⊥ ∨ W = GeneralisedHeckeEigenspace₂ D U σ S A D.β
def P2 : Prop := ArtinGalois.RCt.A2o → ArtinGalois.RCt.FrN → ArtinGalois.RCt.ParDAll → L1b → P2c D
end ArtinGalois.CuspidalCohomologyInputs

namespace ArtinGalois.CuspidalCohomologyInputs
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut
open scoped TensorProduct
variable {B : Base} (D : Datum B)
def IsAlpha (g : DworkFamily.St.AbsGaloisRat) (α : GL (Fin D.N) D.K →* GL (Fin D.N) D.K) : Prop :=
  GalK D g ∧ ∀ (x : GL (Fin D.N) D.K) (a b : Fin D.N),
    if g ∈ DworkFamily.St.Gal B.E then ((α x).val a b : DworkFamily.St.Qb) = g (x.val a b : DworkFamily.St.Qb)
    else (((α x)⁻¹).val b a : DworkFamily.St.Qb) = g (x.val a b : DworkFamily.St.Qb)
def IsGamDat (U : Subgroup (FiniteAdelicGL₁₁ D)) {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
    (g : DworkFamily.St.AbsGaloisRat) (α : GL (Fin D.N) D.K →* GL (Fin D.N) D.K) (Ah : FiniteAdelicGL₁₁ D →* FiniteAdelicGL₁₁ D) (J : V →ₗ[ℂ] V)
    (ψ : Rep.res α (Rep.of (DiagonalInvariantFunctionsRep D U σ)) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) : Prop :=
  IsAlpha D g α ∧
  (∃ (gK : D.K →+* D.K) (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K),
    (∀ x : D.K, ((gK x : D.K) : DworkFamily.St.Qb) = g (x : DworkFamily.St.Qb)) ∧ Continuous a ∧
    (∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gK x)) ∧
    ∀ u, Ah u = if g ∈ DworkFamily.St.Gal B.E then Matrix.GeneralLinearGroup.map (a : _ →+* _) u
      else inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map (a : _ →+* _) u)) ∧
  (∀ γ, Ah (iK D γ) = iK D (α γ)) ∧ (∀ u, u ∈ U ↔ Ah u ∈ U) ∧ Function.Bijective J ∧
  (∀ γ v, J (σ (α γ) v) = σ γ (J v)) ∧
  ∀ (f : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U) x, ((ψ.hom f : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U) : FiniteAdelicGL₁₁ D → V) x = J ((f : FiniteAdelicGL₁₁ D → V) (Ah x))
def GaloisSignOnCohomology : Prop := IsGalois D.F D.K → ∃ (𝔞 : Type) (_ : AddCommGroup 𝔞) (_ : Module ℂ 𝔞) (_ : FiniteDimensional ℂ 𝔞)
    (ρa : DworkFamily.St.AbsGaloisRat → 𝔞 →ₗ[ℂ] 𝔞),
  (∀ g h, GalK D g → GalK D h → ρa (g * h) = ρa h ∘ₗ ρa g) ∧ (∀ g ∈ DworkFamily.St.Gal D.K, ρa g = LinearMap.id) ∧
  (∀ v : 𝔞, (∀ g, GalK D g → ρa g v = v) → v = 0) ∧
  ∀ (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin D.N) D.K) V), ArtinGalois.RCt.IsWt wt σ →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N), Lev D U Uw S → Sph f.φ → UnitaryTraceFormula.RegAlg f →
    IsInv (D := D) (hn ▸ f.φ) → (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) →
  ∃ ι : HcV D U σ (D.β + 1) →ₗ[ℂ] 𝔞 ⊗[ℂ] HcV D U σ D.β,
    Set.InjOn ι (GeneralisedHeckeEigenspace₂ D U σ S A (D.β + 1)) ∧
    (∀ x ∈ GeneralisedHeckeEigenspace₂ D U σ S A (D.β + 1), ι x ∈ LinearMap.range (LinearMap.lTensor 𝔞 (GeneralisedHeckeEigenspace₂ D U σ S A D.β).subtype)) ∧
    (∀ (T : HcV D U σ (D.β + 1) →ₗ[ℂ] _) (T' : HcV D U σ D.β →ₗ[ℂ] _) (t : FiniteAdelicGL₁₁ D)
        (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)), (∀ w ∉ S, comp D t w = 1) → IsDoubleCosetHeckeOperator₃ D U σ t φ →
        T = CohomologyEndomorphism₂ D U σ φ (D.β + 1) → T' = CohomologyEndomorphism₂ D U σ φ D.β →
        ∀ x ∈ GeneralisedHeckeEigenspace₂ D U σ S A (D.β + 1), ι (T x) = LinearMap.lTensor 𝔞 T' (ι x)) ∧
    ∀ (g : DworkFamily.St.AbsGaloisRat) α Ah J ψ, IsGamDat D U σ g α Ah J ψ →
      ∀ x ∈ GeneralisedHeckeEigenspace₂ D U σ S A (D.β + 1), ι ((groupCohomology.map α ψ (D.β + 1)).hom x) =
        TensorProduct.map (ρa g) ((groupCohomology.map α ψ D.β).hom) (ι x)
def GaloisSignOfCuspidalDescription : Prop := P2c D → GaloisSignOnCohomology D
end ArtinGalois.CuspidalCohomologyInputs

namespace ArtinGalois.CuspidalCohomologyInputs
open ArtinGalois.Fam
def EigensystemIsIsobaricForAll : Prop := ∀ {B : Base} (D : Datum B), EigensystemIsIsobaricOfParameters D
def AutPermutesSatakeSystemsForAll : Prop := ∀ {B : Base} (D : Datum B), L1c D
def CuspidalDescriptionForAll : Prop := ∀ {B : Base} (D : Datum B), P2 D
def GaloisSignForAll : Prop := ∀ {B : Base} (D : Datum B), GaloisSignOfCuspidalDescription D
end ArtinGalois.CuspidalCohomologyInputs
