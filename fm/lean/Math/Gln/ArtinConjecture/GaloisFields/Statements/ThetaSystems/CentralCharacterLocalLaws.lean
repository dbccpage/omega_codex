import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.LocalTestFunctions
import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalForms.Part11
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Cen2
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter
variable {k : Fld} [NumberField k]
def zFin (z : (RamanujanSelberg.Ad k)ˣ) : (RamanujanSelberg.Ad k)ˣ :=
  MulEquiv.prodUnits.symm (1, (MulEquiv.prodUnits z).2)
def finitePlaceIdele (w : RamanujanSelberg.Pl k) (x : (w.adicCompletion k)ˣ) : (RamanujanSelberg.Ad k)ˣ where
  val := ((1 : InfiniteAdeleRing k), RestrictedProduct.mulSingle (fun v : RamanujanSelberg.Pl k => v.adicCompletionIntegers k) w x.val)
  inv := ((1 : InfiniteAdeleRing k), RestrictedProduct.mulSingle (fun v : RamanujanSelberg.Pl k => v.adicCompletionIntegers k) w x⁻¹.val)
  val_inv := Prod.ext (mul_one _) (by
    apply RestrictedProduct.ext
    intro v
    show RestrictedProduct.mulSingle (fun v : RamanujanSelberg.Pl k => v.adicCompletionIntegers k) w x.val v *
      RestrictedProduct.mulSingle (fun v : RamanujanSelberg.Pl k => v.adicCompletionIntegers k) w x⁻¹.val v = 1
    by_cases h : v = w
    · subst h; simp [RestrictedProduct.mulSingle_eq_same]
    · simp [RestrictedProduct.mulSingle_eq_of_ne _ _ h])
  inv_val := Prod.ext (mul_one _) (by
    apply RestrictedProduct.ext
    intro v
    show RestrictedProduct.mulSingle (fun v : RamanujanSelberg.Pl k => v.adicCompletionIntegers k) w x⁻¹.val v *
      RestrictedProduct.mulSingle (fun v : RamanujanSelberg.Pl k => v.adicCompletionIntegers k) w x.val v = 1
    by_cases h : v = w
    · subst h; simp [RestrictedProduct.mulSingle_eq_same]
    · simp [RestrictedProduct.mulSingle_eq_of_ne _ _ h])

def zc (w : RamanujanSelberg.Pl k) (z : (RamanujanSelberg.Ad k)ˣ) : (w.adicCompletion k)ˣ :=
  Units.map ((RestrictedProduct.evalMonoidHom (fun v : RamanujanSelberg.Pl k => v.adicCompletion k) w).comp
    (RingHom.snd (InfiniteAdeleRing k) (FiniteAdeleRing (𝓞 k) k)).toMonoidHom) z


def SplitCentralLawOnS : Prop := ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc → ∀ (k : Fld) [NumberField k] [IsCMField k] (G : Glob (maximalRealSubfield k) k)
  (Q : QS G) (m : ℕ) (ωv : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E : SplitWhittakerFamily Q m Φ),
  Q.Test ωv Φ → (∀ o, (E.τ₁ o).IsDual (E.τ₂ o)) → (∀ o, Φ = Q.SplitTestFunctionOfWhittaker (E.W₁ o) (E.W₂ o)) →
  ∀ (φ : RamanujanSelberg.G k (m + 1) → ℂ) (ω : (RamanujanSelberg.Ad k)ˣ → ℂ), RamanujanSelberg.IsCuspForm φ → (∀ z g, φ (RamanujanSelberg.blockScalarDiagonal (m + 1) z * g) = ω z * φ g) →
    (∀ o, ArtinGalois.Aut.Loc Q.w φ (E.τ₁ o)) →
    (∃ φ', ArtinGalois.FieldTowers.InSpan φ φ' ∧ φ' ≠ 0 ∧ IsOpen {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding Q.w g) = φ' h}) →
    (∃ M, Φ M ≠ 0) → ∀ x, (ωv x : ℂ) * ω (finitePlaceIdele Q.w x) = 1

def SplitCentralLawUnramified : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ∀ (k : Fld) [NumberField k] [IsCMField k] (G : Glob (maximalRealSubfield k) k)
  (Q : QS G) (m : ℕ) (ωv : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E : SplitWhittakerFamily Q m Φ)
  (c ζ : ℂ) (P : E.Ω → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ), Q.Test ωv Φ → c ≠ 0 → (∀ o, E.f o = c) →
  (∀ o, (P o).det = 1) → (∀ o, IsUnramifiedWithPowerSums (E.τ₁ o) fun j => ((ζ • P o) ^ j).trace) →
  ∀ (φ : RamanujanSelberg.G k (m + 1) → ℂ) (ω : (RamanujanSelberg.Ad k)ˣ → ℂ) (a : Multiset ℂ), (∀ z g, φ (RamanujanSelberg.blockScalarDiagonal (m + 1) z * g) = ω z * φ g) →
    φ ≠ 0 → RamanujanSelberg.Sat Q.w φ a → a.prod = ζ ^ (m + 1) → ∀ x, (ωv x : ℂ) * ω (finitePlaceIdele Q.w x) = 1

def InertCentralLawUnramified : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ∀ (k : Fld) [NumberField k] [IsCMField k] (G : Glob (maximalRealSubfield k) k)
  (Q : QL G) (m : ℕ) (ωv : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E : EllipticWhittakerLocal.Fam Q m Φ)
  (c : ℂ) (P : E.Ω → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ), Q.Test ωv Φ → c ≠ 0 → (∀ o, E.f o = c) →
  (∀ o, (P o).det = 1) → (∀ o, IsUnramifiedWithPowerSums (E.τ o) fun j => (P o ^ j).trace) → ∀ x, ωv x = 1

def GlobLaw : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.PW.MemShape → ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k →
  ∀ (Tw : Tower2 k) (n e : ℕ) (t : Tw.Dat) (f : RamanujanSelberg.Form k), Tw.N = 2 * n + 1 → Tw.Member e t f →
  ∀ ω, HasCentralCharacter₂ f ω → ∀ (g : GlobalChoices k) (z : (RamanujanSelberg.Ad k)ˣ), ω (zFin z) = ∏ᶠ v : (places k).V,
    if (places k).split v then (ω (finitePlaceIdele v.1 (zc v.1 (z⁻¹ * Units.map g.c.toRingHom.toMonoidHom z))))⁻¹ else 1
end ArtinGalois.AutomorphicHeckeAnalysis.Cen2
