import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.PrimeLevelPerfectness

namespace PadicSections
namespace K

open B V

structure ClPerf_Cov (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'] (l : ℕ) (f : F) where
  y : F'
  ζ : k
  si : F' ≃ₐ[F] F'
  hy : y ^ l = algebraMap F F' f
  hadj : IntermediateField.adjoin F {y} = ⊤
  hrk : Module.finrank F F' = l
  hfin : FiniteDimensional F F'
  hgal : IsGalois F F'
  hζ : IsPrimitiveRoot ζ l
  hsi : si y = algebraMap k F' ζ * y
  res : HPlace k F' → HPlace k F
  hres : ∀ P' : HPlace k F', LiesOverWithRamificationIndex P' (res P') 1

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
  [Algebra F F'] [IsScalarTower k F F'] {l : ℕ} {f : F}

theorem ClPerf_keep (e : F' ≃ₐ[F] F') (a : k) : e (algebraMap k F' a) = algebraMap k F' a := by
  rw [IsScalarTower.algebraMap_apply k F F', AlgEquiv.commutes]

def ConstantPreservingAut₄ (e : F' ≃ₐ[F] F') : ConstantPreservingAut₃ k F' where
  σ := e.toRingEquiv
  keep := fun a => ⟨a, ClPerf_keep e a⟩
  keep_symm := fun a => ⟨a, ClPerf_keep e.symm a⟩

noncomputable def ClPerf_Cov.push (c : ClPerf_Cov k F F' l f) : HDiv k F' →+ HDiv k F :=
  Finsupp.mapDomain.addMonoidHom c.res

variable (F) in
noncomputable def ConjugateProduct (h : F') : F' := ∏ᶠ τ : F' ≃ₐ[F] F', τ h

def ClPerf_Std (k F F' : Type) [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    (l : ℕ) (f : F) (D : HDiv k F) : Prop :=
  IsFunField k F ∧ IsFunField k F' ∧ l.Prime ∧ (l : k) ≠ 0 ∧ f ≠ 0 ∧ IsDivOf k F f (l • D)


def ExistsKummerCover : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ (l : ℕ), l.Prime → (l : k) ≠ 0 → ∀ (f : F) (D : HDiv k F), f ≠ 0 → IsDivOf k F f (l • D) →
      (∀ g : F, g ^ l ≠ f) →
      ∃ (F' : Type) (_ : Field F') (_ : Algebra k F') (_ : Algebra F F') (_ : IsScalarTower k F F'),
        IsFunField k F' ∧ Nonempty (ClPerf_Cov k F F' l f)

def KummerCoverActsFreelyOnPlaces : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'] (l : ℕ) (f : F) (D : HDiv k F) (c : ClPerf_Cov k F F' l f),
    ClPerf_Std k F F' l f D →
    ∀ (W : HPlace k F') (τ τ' : F' ≃ₐ[F] F'),
      HPlace.push (ConstantPreservingAut₄ τ) W = HPlace.push (ConstantPreservingAut₄ τ') W → τ = τ'

def KummerCoverFibreIsOrbit : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'] (l : ℕ) (f : F) (D : HDiv k F) (c : ClPerf_Cov k F F' l f),
    ClPerf_Std k F F' l f D →
    ∀ P : HPlace k F, ∃ W : HPlace k F', c.res W = P ∧
      ∀ P' : HPlace k F', c.res P' = P ↔ ∃ τ : F' ≃ₐ[F] F', P' = HPlace.push (ConstantPreservingAut₄ τ) W

def KummerCoverNormMemBase : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'] (l : ℕ) (f : F) (D : HDiv k F) (c : ClPerf_Cov k F F' l f),
    ClPerf_Std k F F' l f D →
    ∀ h : F', ∃ n : F, algebraMap F F' n = ConjugateProduct F h

def KummerRootDivisorEqPullback : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'] (l : ℕ) (f : F) (D : HDiv k F) (c : ClPerf_Cov k F F' l f),
    ClPerf_Std k F F' l f D →
    ∃ E : HDiv k F', IsDivOf k F' c.y E ∧ ∀ P' : HPlace k F', E P' = D (c.res P')

def KummerNormDivisorEqPushforward : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'] (l : ℕ) (f : F) (D : HDiv k F) (c : ClPerf_Cov k F F' l f),
    ClPerf_Std k F F' l f D →
    ∀ (h : F') (E : HDiv k F') (n : F), h ≠ 0 → IsDivOf k F' h E →
      algebraMap F F' n = ConjugateProduct F h → IsDivOf k F n (c.push E)

def ValueOnPushforwardDivisor : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'] (l : ℕ) (f : F) (D : HDiv k F) (c : ClPerf_Cov k F F' l f),
    ClPerf_Std k F F' l f D →
    ∀ (a : F) (E : HDiv k F') (z : k), IsValueOnDivisor (algebraMap F F' a) E z →
      IsValueOnDivisor a (c.push E) z

def NormValueEqValueOnPullback : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'] (l : ℕ) (f : F) (D : HDiv k F) (c : ClPerf_Cov k F F' l f),
    ClPerf_Std k F F' l f D →
    ∀ (h : F') (n : F) (E : HDiv k F') (b : k), (∀ P' : HPlace k F', E P' = D (c.res P')) →
      algebraMap F F' n = ConjugateProduct F h → IsValueOnDivisor h E b → IsValueOnDivisor n D b

def KummerRootValueAtConjugatePlace : Prop :=
  ∀ (k F F' : Type) [Field k] [IsAlgClosed k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
    [Algebra F F'] [IsScalarTower k F F'] (l : ℕ) (f : F) (D : HDiv k F) (c : ClPerf_Cov k F F' l f),
    ClPerf_Std k F F' l f D →
    ∀ (Q : HPlace k F') (a : k), IsValueAtPlace Q c.y a →
      IsValueAtPlace (HPlace.push (ConstantPreservingAut₄ c.si) Q) c.y (c.ζ⁻¹ * a)

def PrimeLevelPerfectnessOfKummerCover : Prop :=
  ExistsKummerCover → KummerCoverActsFreelyOnPlaces → KummerCoverFibreIsOrbit → KummerCoverNormMemBase → KummerRootDivisorEqPullback →
    KummerNormDivisorEqPushforward → ValueOnPushforwardDivisor → NormValueEqValueOnPullback → KummerRootValueAtConjugatePlace → WeilReciprocity₂.{0} →
    DivisorMovingLemma₂.{0} → WeilPairingPerfectPrimeLevel

end K
end PadicSections
