import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.GaloisStability
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
def SatakeParametersAlmostUnique {F : Type} [Field F] [NumberField F] {n : ℕ} (φ : RamanujanSelberg.G F n → ℂ) : Prop :=
  ∀ᶠ w in Filter.cofinite, ∀ ψ ∈ SatakeSpan φ, ψ ≠ 0 → ∀ a b, RamanujanSelberg.Sat w ψ a → RamanujanSelberg.Sat w φ b → a = b
def CuspSpaceGaloisStableSatake : Prop := ∀ {B : Base} (D : Datum B) (U : Subgroup (FiniteAdelicGL₁₁ D)) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (GL (Fin D.N) D.K) V) (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N), Sph f.φ → IsInv (D := D) (hn ▸ f.φ) →
  SatakeParametersAlmostUnique (hn ▸ f.φ) →
  ∀ (g : DworkFamily.St.AbsGaloisRat) α Ah J ψ, IsGamDat D U σ g α Ah J ψ → ∀ gK a, IsGamA D g gK Ah a →
  ∀ χ ∈ SatakeSpan (hn ▸ f.φ), (fun x => χ (AhA D g a x)) ∈ SatakeSpan (hn ▸ f.φ)
def Fac {B : Base} (D : Datum B) (a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K) (w w' : RamanujanSelberg.Pl D.K) : Prop :=
  ∃ e : w.adicCompletion D.K ≃+* w'.adicCompletion D.K, (∀ x, Valued.v (e x) = Valued.v x) ∧
    ∀ x, a (show AdeleRing (𝓞 D.K) D.K from
      (0, RestrictedProduct.single (fun u : RamanujanSelberg.Pl D.K => u.adicCompletionIntegers D.K) w x)) =
      (show AdeleRing (𝓞 D.K) D.K from
      (0, RestrictedProduct.single (fun u : RamanujanSelberg.Pl D.K => u.adicCompletionIntegers D.K) w' (e x)))
def MvFn : Prop := ∀ {B : Base} (D : Datum B) (g : DworkFamily.St.AbsGaloisRat), GalK D g →
  (∀ w : RamanujanSelberg.Pl D.K, ∃ w', MapsPlaceTo₅ D g w w' ∧ RamanujanSelberg.q w' = RamanujanSelberg.q w) ∧
  (∀ w w₁ w₂ : RamanujanSelberg.Pl D.K, MapsPlaceTo₅ D g w w₁ → MapsPlaceTo₅ D g w w₂ → w₁ = w₂) ∧
  ∀ w₁ w₂ w' : RamanujanSelberg.Pl D.K, MapsPlaceTo₅ D g w₁ w' → MapsPlaceTo₅ D g w₂ w' → w₁ = w₂
def AdPerm : Prop := ∀ {B : Base} (D : Datum B) (g : DworkFamily.St.AbsGaloisRat) (gK : D.K →+* D.K) (Ah : FiniteAdelicGL₁₁ D →* FiniteAdelicGL₁₁ D)
  (a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K), GalK D g → IsGamA D g gK Ah a →
  ∀ w w' : RamanujanSelberg.Pl D.K, MapsPlaceTo₅ D g w w' → Fac D a w w'
def AdHomeo : Prop := ∀ {B : Base} (D : Datum B) (g : DworkFamily.St.AbsGaloisRat) (gK : D.K →+* D.K) (Ah : FiniteAdelicGL₁₁ D →* FiniteAdelicGL₁₁ D)
  (a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K), GalK D g → IsGamA D g gK Ah a → Continuous a.symm
def SatMv : Prop := ∀ {B : Base} (D : Datum B) (g : DworkFamily.St.AbsGaloisRat) (gK : D.K →+* D.K) (Ah : FiniteAdelicGL₁₁ D →* FiniteAdelicGL₁₁ D)
  (a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K), GalK D g → IsGamA D g gK Ah a →
  ∀ w w' : RamanujanSelberg.Pl D.K, Fac D a w w' → RamanujanSelberg.q w = RamanujanSelberg.q w' → ∀ (χ : RamanujanSelberg.G D.K D.N → ℂ) (b : Multiset ℂ), RamanujanSelberg.Sat w' χ b →
  RamanujanSelberg.Sat w (fun x => χ (AhA D g a x)) (if g ∈ DworkFamily.St.Gal B.E then b else b.map (·⁻¹))
def CuspMv : Prop := ∀ {B : Base} (D : Datum B) (g : DworkFamily.St.AbsGaloisRat) (gK : D.K →+* D.K) (Ah : FiniteAdelicGL₁₁ D →* FiniteAdelicGL₁₁ D)
  (a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K), GalK D g → IsGamA D g gK Ah a → Continuous a.symm →
  ∀ χ : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm χ → RamanujanSelberg.IsCuspForm (fun x => χ (AhA D g a x))
def SatUAll : Prop := ∀ (K : DworkFamily.St.Fld) [NumberField K] (n : ℕ) (φ : RamanujanSelberg.G K n → ℂ), 0 < n → IsAlmostSphericalCuspForm φ → SatakeParametersAlmostUnique φ
def SatUOf : Prop := (∃ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r) → StrongMultiplicityOneHypothesis → SatUAll
def CuspSpaceStableOfTransport : Prop := MvFn → AdPerm → AdHomeo → SatMv → CuspMv → CuspSpaceGaloisStableSatake
end ArtinGalois.HarmonicFormComparison
