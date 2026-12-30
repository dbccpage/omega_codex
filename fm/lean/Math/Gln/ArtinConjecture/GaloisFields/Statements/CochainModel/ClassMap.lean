import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.DeRhamResolution
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)
def IsChevalleyEilenbergOnForms {V : Type} [AddCommGroup V] [Module ℂ V] (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V)
    (U : Subgroup (FiniteAdelicGL₁₁ D)) (d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)) : Prop :=
  ∀ n (ω : Om D j ρi U n) X x (ℓ : Module.Dual ℂ V), ℓ (((d n ω : Om D j ρi U (n + 1)) : Alt D V (n + 1)) X x) =
    diagonalChevalleyEilenbergValue D j ρi n (ω : Alt D V n) X ℓ x
def zV : ComplexLieAlgebraCoordinates D := fun ι => if Phi D j ι then 1 else -1
def HorizontalCochains {V : Type} [AddCommGroup V] [Module ℂ V] (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V)
    (U : Subgroup (FiniteAdelicGL₁₁ D)) (φ : RamanujanSelberg.G D.K D.N → ℂ) (i : ℕ) : Submodule ℂ (Alt D V i) :=
  Coch D j ρi U φ i ⊓
  { carrier := {ω | ∀ (X : Fin i → ComplexLieAlgebraCoordinates D) m (c : ℂ), X m = c • zV D j → ω X = 0}
    add_mem' := fun ha hb X m c h => by simp [ha X m c h, hb X m c h]
    zero_mem' := fun _ _ _ _ => rfl
    smul_mem' := fun c' a ha X m c h => by simp [ha X m c h] }
end ArtinGalois.HarmonicFormComparison

namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
def NaturalClassMapExists : Prop := ∃ CL : ∀ (Γ : Type) [Group Γ] (M : Rep.{0} ℂ Γ) (R : LocallySymmetricDeRham.RepComplex ℂ Γ) (_ : M ⟶ R.X 0) (k : ℕ),
    R.X k → groupCohomology M k,
  (∀ (Γ : Type) [Group Γ] (M : Rep.{0} ℂ Γ) (R : LocallySymmetricDeRham.RepComplex ℂ Γ) (e : M ⟶ R.X 0),
    Function.Injective e.hom → (∀ v, (R.d 0).hom v = 0 ↔ v ∈ Set.range e.hom) →
    (∀ k v, (R.d (k + 1)).hom v = 0 → v ∈ Set.range (R.d k).hom) → (∀ k, LocallySymmetricDeRham.Acyc (R.X k)) →
    (∀ k x, ∃ v, (∀ γ, (R.X k).ρ γ v = v) ∧ (R.d k).hom v = 0 ∧ CL Γ M R e k v = x) ∧
    (∀ k v v' (t : ℂ), (∀ γ, (R.X k).ρ γ v = v) → (R.d k).hom v = 0 → (∀ γ, (R.X k).ρ γ v' = v') →
      (R.d k).hom v' = 0 → CL Γ M R e k (t • v + v') = t • CL Γ M R e k v + CL Γ M R e k v') ∧
    (∀ v, (∀ γ, (R.X 0).ρ γ v = v) → (R.d 0).hom v = 0 → CL Γ M R e 0 v = 0 → v = 0) ∧
    ∀ k v, (∀ γ, (R.X (k + 1)).ρ γ v = v) → (R.d (k + 1)).hom v = 0 →
      (CL Γ M R e (k + 1) v = 0 ↔ ∃ u, (∀ γ, (R.X k).ρ γ u = u) ∧ (R.d k).hom u = v)) ∧
  ∀ (Γ Γ' : Type) [Group Γ] [Group Γ'] (α : Γ' →* Γ) (M : Rep.{0} ℂ Γ) (M' : Rep.{0} ℂ Γ') (ψ : Rep.res α M ⟶ M')
    (R : LocallySymmetricDeRham.RepComplex ℂ Γ) (R' : LocallySymmetricDeRham.RepComplex ℂ Γ') (e : M ⟶ R.X 0) (e' : M' ⟶ R'.X 0) (F : ∀ k, R.X k →ₗ[ℂ] R'.X k),
    Function.Injective e.hom → (∀ v, (R.d 0).hom v = 0 ↔ v ∈ Set.range e.hom) →
    (∀ k v, (R.d (k + 1)).hom v = 0 → v ∈ Set.range (R.d k).hom) → (∀ k, LocallySymmetricDeRham.Acyc (R.X k)) →
    Function.Injective e'.hom → (∀ v, (R'.d 0).hom v = 0 ↔ v ∈ Set.range e'.hom) →
    (∀ k v, (R'.d (k + 1)).hom v = 0 → v ∈ Set.range (R'.d k).hom) → (∀ k, LocallySymmetricDeRham.Acyc (R'.X k)) →
    (∀ k γ v, F k ((R.X k).ρ (α γ) v) = (R'.X k).ρ γ (F k v)) →
    (∀ k v, F (k + 1) ((R.d k).hom v) = (R'.d k).hom (F k v)) → (∀ m, F 0 (e.hom m) = e'.hom (ψ.hom m)) →
    ∀ k v, (∀ γ, (R.X k).ρ γ v = v) → (R.d k).hom v = 0 →
      CL Γ' M' R' e' k (F k v) = (groupCohomology.map α ψ k).hom (CL Γ M R e k v)
def DeRhamResolution : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S, Lev D U Uw S →
  ∃ (d : ∀ n, Rep.of (DifferentialFormsRep D j ρi U n) ⟶ Rep.of (DifferentialFormsRep D j ρi U (n + 1)))
    (aug : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DifferentialFormsRep D j ρi U 0)),
    IsChevalleyEilenbergOnForms D j ρi U (fun n v => (d n).hom v) ∧
    IsAug D j ρi U (fun f => ((aug.hom f : Om D j ρi U 0) : Alt D V 0)) ∧
    Function.Injective aug.hom ∧ (∀ v, (d 0).hom v = 0 ↔ v ∈ Set.range aug.hom) ∧
    (∀ n v, (d (n + 1)).hom ((d n).hom v) = 0) ∧
    (∀ n v, (d (n + 1)).hom v = 0 → v ∈ Set.range (d n).hom) ∧ ∀ n, LocallySymmetricDeRham.Acyc (Rep.of (DifferentialFormsRep D j ρi U n) : Rep ℂ (GL (Fin D.N) D.K))
def ChainG : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S, Lev D U Uw S → ∀ (g : DworkFamily.St.AbsGaloisRat) α Ah J ψ, IsGamDat D U σ g α Ah J ψ → ∀ gK a, IsGamA D g gK Ah a →
  (∀ k, ∀ ω ∈ Om D j ρi U k, GaloisActionOnCochains D k gK (AhA D g a) J ω ∈ Om D j ρi U k) ∧
  (∀ d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1), IsChevalleyEilenbergOnForms D j ρi U d → ∀ k (ω : Om D j ρi U k)
      (h : GaloisActionOnCochains D k gK (AhA D g a) J ω ∈ Om D j ρi U k),
      GaloisActionOnCochains D (k + 1) gK (AhA D g a) J (d k ω) = d k ⟨_, h⟩) ∧
  (∀ k γ ω, GaloisActionOnCochains D k gK (AhA D g a) J (RationalLeftTranslation D (V := V) k (α γ) ω) = RationalLeftTranslation D (V := V) k γ (GaloisActionOnCochains D k gK (AhA D g a) J ω)) ∧
  ∀ aug : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U → Alt D V 0, IsAug D j ρi U aug →
    ∀ f, aug (ψ.hom f) = GaloisActionOnCochains D 0 gK (AhA D g a) J (aug f)
def ChainH : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S, Lev D U Uw S → ∀ (t : FiniteAdelicGL₁₁ D) (φ' : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)), IsDoubleCosetHeckeOperator₃ D U σ t φ' →
  ∃ F : ∀ k, Om D j ρi U k →ₗ[ℂ] Om D j ρi U k,
    (∀ k (ω : Om D j ρi U k), IsHeckeImageCochain D U t (ω : Alt D V k) (F k ω : Alt D V k)) ∧
    (∀ k γ ω, F k (DifferentialFormsRep D j ρi U k γ ω) = DifferentialFormsRep D j ρi U k γ (F k ω)) ∧
    (∀ d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1), IsChevalleyEilenbergOnForms D j ρi U d → ∀ k ω, F (k + 1) (d k ω) = d k (F k ω)) ∧
    ∀ aug : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U → Alt D V 0, IsAug D j ρi U aug →
      ∀ f (h : aug f ∈ Om D j ρi U 0) (h' : aug (φ'.hom f) ∈ Om D j ρi U 0), F 0 ⟨_, h⟩ = ⟨_, h'⟩
def HarmonicCochainsAreClosedForms : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N), Lev D U Uw S → Sph f.φ → UnitaryTraceFormula.RegAlg f →
  (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) →
  ∀ (d : ∀ n, Om D j ρi U n → Om D j ρi U (n + 1)), IsChevalleyEilenbergOnForms D j ρi U d →
  ∀ i, (i = D.β ∨ i = D.β + 1) →
    Coch D j ρi U (hn ▸ f.φ) i ≤ Om D j ρi U i ∧
    (∀ ω (h : ω ∈ Om D j ρi U i), ω ∈ Coch D j ρi U (hn ▸ f.φ) i →
      d i ⟨ω, h⟩ = 0 ∧ ∀ γ, DifferentialFormsRep D j ρi U i γ ⟨ω, h⟩ = ⟨ω, h⟩) ∧
    ∀ cl : Om D j ρi U i → HcV D U σ i,
      (∀ x, ∃ v, (∀ γ, DifferentialFormsRep D j ρi U i γ v = v) ∧ d i v = 0 ∧ cl v = x) →
      (∀ v v' (t : ℂ), (∀ γ, DifferentialFormsRep D j ρi U i γ v = v) → d i v = 0 → (∀ γ, DifferentialFormsRep D j ρi U i γ v' = v') →
        d i v' = 0 → cl (t • v + v') = t • cl v + cl v') →
      (∀ v, (∀ γ, DifferentialFormsRep D j ρi U i γ v = v) → d i v = 0 → (cl v = 0 ↔ ∃ (k : ℕ) (u : Om D j ρi U k) (hk : k + 1 = i),
        (∀ γ, DifferentialFormsRep D j ρi U k γ u = u) ∧ (hk ▸ d k u : Om D j ρi U i) = v)) →
      (∀ (t : FiniteAdelicGL₁₁ D) (φ' : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)), IsDoubleCosetHeckeOperator₃ D U σ t φ' →
        ∀ v v' : Om D j ρi U i, (∀ γ, DifferentialFormsRep D j ρi U i γ v = v) → d i v = 0 → IsHeckeImageCochain D U t (v : Alt D V i) (v' : Alt D V i) →
          cl v' = CohomologyEndomorphism₂ D U σ φ' i (cl v)) →
      Set.InjOn (fun ω : Om D j ρi U i => cl ω) {ω | (ω : Alt D V i) ∈ HorizontalCochains D j ρi U (hn ▸ f.φ) i} ∧
      (fun ω : Om D j ρi U i => cl ω) '' {ω | (ω : Alt D V i) ∈ HorizontalCochains D j ρi U (hn ▸ f.φ) i} =
        (GeneralisedHeckeEigenspace₂ D U σ S A i : Set (HcV D U σ i))
def CochainsGaloisStable : Prop := ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N), Lev D U Uw S → Sph f.φ → IsInv (D := D) (hn ▸ f.φ) →
  ∀ (g : DworkFamily.St.AbsGaloisRat) α Ah J ψ, IsGamDat D U σ g α Ah J ψ → ∀ gK a, IsGamA D g gK Ah a →
  ∀ i, (∀ ω ∈ Coch D j ρi U (hn ▸ f.φ) i, GaloisActionOnCochains D i gK (AhA D g a) J ω ∈ Coch D j ρi U (hn ▸ f.φ) i) ∧
    ∀ ω ∈ HorizontalCochains D j ρi U (hn ▸ f.φ) i, GaloisActionOnCochains D i gK (AhA D g a) J ω ∈ HorizontalCochains D j ρi U (hn ▸ f.φ) i
def CochLow : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type}
  [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
  (ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V), ArtinGalois.RCt.IsWt wt σ → IsArchimedeanExtension D j σ ρi →
  ∀ U Uw S (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N), Lev D U Uw S → Sph f.φ → UnitaryTraceFormula.RegAlg f →
  (∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) → (∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) → ∀ i < D.β, Coch D j ρi U (hn ▸ f.φ) i = ⊥
def CochainModelOfInjectiveSurjective : Prop := CochainMapInjective → CochainMapSurjective → CochainsGaloisStable → CBm
def DeRhamComparisonOfResolution : Prop := NaturalClassMapExists → DeRhamResolution → ChainG → ChainH → HarmonicCochainsAreClosedForms → CochainsGaloisStable → CochLow → DeRhamGaloisHeckeComparison
end ArtinGalois.HarmonicFormComparison
