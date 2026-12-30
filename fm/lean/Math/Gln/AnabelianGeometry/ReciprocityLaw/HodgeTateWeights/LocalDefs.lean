import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
open NumberField Filter
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)

section
variable {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime] (X : Extension K)
  (ι : AlgebraicClosure K →+* PadicAlgCl ℓ)

def Induces [NumberField K] (v : Place K) : Prop :=
  ∀ x ∈ v.asIdeal, ‖ι (algebraMap K _ (x : K))‖ < 1

def decomposition : Subgroup (padicAbsGaloisGroup ℓ) :=
  fixingSubgroup _ (Set.range fun x : K => ι (algebraMap K _ x))

def localGroup : Subgroup (X.E × padicAbsGaloisGroup ℓ) where
  carrier := {z | ∀ y, ι (X.proj z.1 y) = z.2 (ι y)}
  one_mem' := by simp
  mul_mem' {a b} ha hb y := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, AlgEquiv.mul_apply]
    rw [ha, hb]
  inv_mem' {a} ha y := a.2.injective (by rw [← ha]; simp)

def localProj : localGroup X ι →* decomposition ι :=
  ((MonoidHom.snd _ _).comp (localGroup X ι).subtype).codRestrict _ fun z => by
    rintro ⟨_, x, rfl⟩
    exact (z.2 _).symm.trans (by simp)

def LocalWeights : Prop := AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne ℓ (localProj X ι) ∧ AbsoluteGrothendieck.CharacterOnH2FromWeights.W1E ℓ (localProj X ι)

def IsSmoothAt (g : ℕ) : Prop :=
  AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.IsQuotE ℓ (localProj X ι).ker.subtype (localProj X ι) (nl _) g True

def IsNodalAt (g : ℕ) : Prop :=
  ∃ (k : ℕ) (G : AbsoluteGrothendieck.MarkedGraphOfGroups.CuspidalGraphOfGroups (localProj X ι).ker k 0), AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.LeglessNodalConclusion ℓ (localProj X ι) g G

end

structure LocalBasics : Prop where
  embedding : ∀ (K : Type) [Field K] [NumberField K] (v : Place K), ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime)
    (ι : AlgebraicClosure K →+* PadicAlgCl ℓ), (ℓ : 𝓞 K) ∈ v.asIdeal ∧ Induces ι v
  compact : ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (ℓ : ℕ) [Fact ℓ.Prime]
    (ι : AlgebraicClosure K →+* PadicAlgCl ℓ), CompactSpace (localGroup X ι)
  surface : ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (ℓ : ℕ) [Fact ℓ.Prime]
    (ι : AlgebraicClosure K →+* PadicAlgCl ℓ) (g : ℕ), 2 ≤ g → X.HasType g 0 →
    ∃ α β : Fin g → (localProj X ι).ker, AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.IsClosedSurfaceGroupExtension₂ ℓ (localProj X ι) α β

def LocalOfWeights : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (ℓ : ℕ) [Fact ℓ.Prime]
    (ι : AlgebraicClosure K →+* PadicAlgCl ℓ) (v : Place K), X.IsClosedSurface → Induces ι v →
    X.WeightsAt v → LocalWeights X ι

def LocalOfCurves : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (ℓ : ℕ) [Fact ℓ.Prime]
    (ι : AlgebraicClosure K →+* PadicAlgCl ℓ), X.IsClosedSurface → ℓ ≠ 2 →
    (∀ (Y : X.Level) (V : Y.Layer ℓ), FromCurves V.ρ) → LocalWeights X ι

def CurveOfSmooth : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (ℓ : ℕ) [Fact ℓ.Prime]
    (ι : AlgebraicClosure K →+* PadicAlgCl ℓ) (v : Place K) (g : ℕ), 2 ≤ g → X.HasType g 0 →
    ℓ ≠ 2 → Induces ι v → IsSmoothAt X ι g → v ∈ X.curvePlaces

def VanishingCycle : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (k : ℕ) (G : AbsoluteGrothendieck.MarkedGraphOfGroups.CuspidalGraphOfGroups F k 0) (p : ℕ) [Fact p.Prime], 0 < k →
    AbsoluteGrothendieck.ProfiniteNodalTheorem.HasHyperbolicVertexGroups G (nl F) → AbsoluteGrothendieck.ProfiniteNodalTheorem.PresAll G →
    ∃ (b : _) (U : Subgroup F) (hb : G.y b ∈ U) (φ : U → ℚ_[p]), IsOpen (U : Set F) ∧ U.index ∣ 2 ∧
      Continuous φ ∧ (∀ x y, φ (x * y) = φ x + φ y) ∧ φ ⟨_, hb⟩ ≠ 0

def FinitelyManyNodal : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K) (p : ℕ) [Fact p.Prime] (g : ℕ), 2 ≤ g →
    X.HasType g 0 → (∀ (Y : X.Level) (V : Y.Layer p), ∀ᶠ w in cofinite, PureAt V.ρ w) →
    ∀ᶠ v : Place K in cofinite, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : AlgebraicClosure K →+* PadicAlgCl ℓ),
      ℓ ≠ 2 → Induces ι v → ¬ IsNodalAt X ι g

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
