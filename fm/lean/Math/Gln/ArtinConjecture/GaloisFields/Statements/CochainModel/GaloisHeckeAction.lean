import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B)
abbrev Alt (V : Type) [AddCommGroup V] [Module ℂ V] (i : ℕ) : Type := ComplexLieAlgebraCoordinates D [⋀^Fin i]→ₗ[ℂ] (RamanujanSelberg.G D.K D.N → V)
def AhA (g : DworkFamily.St.AbsGaloisRat) (a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K) : RamanujanSelberg.G D.K D.N →* RamanujanSelberg.G D.K D.N :=
  if g ∈ DworkFamily.St.Gal B.E then Matrix.GeneralLinearGroup.map (a : AdeleRing (𝓞 D.K) D.K →+* AdeleRing (𝓞 D.K) D.K)
  else inverseTransposeHom₄.comp (Matrix.GeneralLinearGroup.map (a : AdeleRing (𝓞 D.K) D.K →+* AdeleRing (𝓞 D.K) D.K))
def IsGamA (g : DworkFamily.St.AbsGaloisRat) (gK : D.K →+* D.K) (Ah : FiniteAdelicGL₁₁ D →* FiniteAdelicGL₁₁ D)
    (a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K) : Prop :=
  (∀ x : D.K, ((gK x : D.K) : DworkFamily.St.Qb) = g (x : DworkFamily.St.Qb)) ∧ Continuous a ∧
  (∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gK x)) ∧
  ∀ u h, IsFinPartA D u h → IsFinPartA D (Ah u) (AhA D g a h)
def GaloisActionOnCochains {V : Type} [AddCommGroup V] [Module ℂ V] (i : ℕ) (gK : D.K →+* D.K)
    (Ahi : RamanujanSelberg.G D.K D.N →* RamanujanSelberg.G D.K D.N) (J : V →ₗ[ℂ] V) : Alt D V i →ₗ[ℂ] Alt D V i where
  toFun ω := ((LinearMap.funLeft ℂ V Ahi).comp (LinearMap.compLeft J (RamanujanSelberg.G D.K D.N))).compAlternatingMap
      (ω.compLinearMap (LinearMap.funLeft ℂ (Matrix (Fin D.N) (Fin D.N) ℂ) (fun ι : D.K →+* ℂ => ι.comp gK)))
  map_add' a b := by ext; simp
  map_smul' c a := by ext; simp
def adelicOfFinitePart (u : FiniteAdelicGL₁₁ D) : RamanujanSelberg.G D.K D.N := Classical.epsilon (IsFinPartA D u)
def IsHeckeImageCochain {V : Type} [AddCommGroup V] [Module ℂ V] (U : Subgroup (FiniteAdelicGL₁₁ D)) (t : FiniteAdelicGL₁₁ D) {i : ℕ} (ω ω' : Alt D V i) : Prop :=
  ∀ X x, ω' X x = ∑ᶠ h ∈ MulAction.orbit U (t : FiniteAdelicGL₁₁ D ⧸ U), ω X (x * adelicOfFinitePart D (Quotient.out h))
end ArtinGalois.HarmonicFormComparison

namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
def DeRhamGaloisHeckeComparison : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N), Lev D U Uw S → Sph f.φ → UnitaryTraceFormula.RegAlg f →
  IsInv (D := D) (hn ▸ f.φ) → (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) →
  ∀ i, (i = D.β ∨ i = D.β + 1) → ∃ e : HcV D U σ i →ₗ[ℂ] Alt D V i,
    Set.InjOn e (GeneralisedHeckeEigenspace₂ D U σ S A i) ∧
    e '' (GeneralisedHeckeEigenspace₂ D U σ S A i : Set (HcV D U σ i)) ⊆ (Coch D j ρi U (hn ▸ f.φ) i : Set (Alt D V i)) ∧
    (i = D.β → e '' (GeneralisedHeckeEigenspace₂ D U σ S A i : Set (HcV D U σ i)) = (Coch D j ρi U (hn ▸ f.φ) i : Set (Alt D V i))) ∧
    (∀ (t : FiniteAdelicGL₁₁ D) (φ' : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)), (∀ w ∉ S, comp D t w = 1) → IsDoubleCosetHeckeOperator₃ D U σ t φ' →
      ∀ x ∈ GeneralisedHeckeEigenspace₂ D U σ S A i, CohomologyEndomorphism₂ D U σ φ' i x ∈ GeneralisedHeckeEigenspace₂ D U σ S A i ∧ IsHeckeImageCochain D U t (e x) (e (CohomologyEndomorphism₂ D U σ φ' i x))) ∧
    ∀ (g : DworkFamily.St.AbsGaloisRat) α Ah J ψ, IsGamDat D U σ g α Ah J ψ → ∀ gK a, IsGamA D g gK Ah a →
      ∀ x ∈ GeneralisedHeckeEigenspace₂ D U σ S A i, (groupCohomology.map α ψ i).hom x ∈ GeneralisedHeckeEigenspace₂ D U σ S A i ∧
        e ((groupCohomology.map α ψ i).hom x) = GaloisActionOnCochains D i gK (AhA D g a) J (e x)
def CochB1 : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B), IsGalois D.F D.K → ∃ (𝔞 : Type) (_ : AddCommGroup 𝔞) (_ : Module ℂ 𝔞)
    (_ : FiniteDimensional ℂ 𝔞) (ρa : DworkFamily.St.AbsGaloisRat → 𝔞 →ₗ[ℂ] 𝔞),
  (∀ g h, GalK D g → GalK D h → ρa (g * h) = ρa h ∘ₗ ρa g) ∧ (∀ g ∈ DworkFamily.St.Gal D.K, ρa g = LinearMap.id) ∧
  (∀ v : 𝔞, (∀ g, GalK D g → ρa g v = v) → v = 0) ∧
  ∀ (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin D.N) D.K) V) (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V),
    ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N), Lev D U Uw S → Sph f.φ → UnitaryTraceFormula.RegAlg f → IsInv (D := D) (hn ▸ f.φ) →
  (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) →
  ∃ κ : Alt D V (D.β + 1) →ₗ[ℂ] 𝔞 ⊗[ℂ] Alt D V D.β,
    Set.InjOn κ (Coch D j ρi U (hn ▸ f.φ) (D.β + 1)) ∧
    (∀ ω ∈ Coch D j ρi U (hn ▸ f.φ) (D.β + 1),
      κ ω ∈ LinearMap.range (LinearMap.lTensor 𝔞 (Coch D j ρi U (hn ▸ f.φ) D.β).subtype)) ∧
    (∀ (t : FiniteAdelicGL₁₁ D) (T1 : Alt D V (D.β + 1) →ₗ[ℂ] Alt D V (D.β + 1)) (T0 : Alt D V D.β →ₗ[ℂ] Alt D V D.β),
      (∀ ω ∈ Coch D j ρi U (hn ▸ f.φ) (D.β + 1), IsHeckeImageCochain D U t ω (T1 ω)) →
      (∀ ω ∈ Coch D j ρi U (hn ▸ f.φ) D.β, IsHeckeImageCochain D U t ω (T0 ω)) →
      ∀ ω ∈ Coch D j ρi U (hn ▸ f.φ) (D.β + 1), κ (T1 ω) = LinearMap.lTensor 𝔞 T0 (κ ω)) ∧
    ∀ (g : DworkFamily.St.AbsGaloisRat) α Ah J ψ, IsGamDat D U σ g α Ah J ψ → ∀ gK a, IsGamA D g gK Ah a →
      ∀ ω ∈ Coch D j ρi U (hn ▸ f.φ) (D.β + 1),
        κ (GaloisActionOnCochains D (D.β + 1) gK (AhA D g a) J ω) = TensorProduct.map (ρa g) (GaloisActionOnCochains D D.β gK (AhA D g a) J) (κ ω)
def ExtEx : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V), ArtinGalois.RCt.IsWt wt σ →
  ∃ ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V, IsArchimedeanExtension D j σ ρi
def GamEx : Prop := ∀ {B : Base} (D : Datum B) (U : Subgroup (FiniteAdelicGL₁₁ D)) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin D.N) D.K) V) (g : DworkFamily.St.AbsGaloisRat) α Ah J ψ, IsGamDat D U σ g α Ah J ψ →
  ∃ gK a, IsGamA D g gK Ah a
def GaloisSignOfDeRham : Prop := CuspidalCohomologyHypothesesFlath → DeRhamGaloisHeckeComparison → CochB1 → ExtEx → GamEx → ∀ {B : Base} (D : Datum B), GaloisSignOnCohomology D
end ArtinGalois.HarmonicFormComparison
