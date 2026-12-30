import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Statement
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Boundary
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFields.EF.MC.ExplicitLocalUnit
open scoped Classical Matrix PowerSeries
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter IsLocalRing Iwasawa
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open Gal (wildLev)
open scoped An Det
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : L.Base p} {F : Fld E} [B.Over F.G] {t : Bool} {X S T : F.Lev} {R W G H : Type} [CommRing R] [IsCNL R] [PComplete p R]
  [CommRing W] [IsCNL W] [PComplete p W] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]

def xi₁ (c : Conds B F Unit (𝔸 R (wildLev F).H)) : Sys F R := fun T => xi (inc R T.LevelClassGroup) (universalTwist F.ε T.toCl.toMonoidHom (1 : MatRep F.G Unit R)) T (c.map (glob (wildLev F) T))

variable {𝔈 : Curve p} (t W)

structure Loc {v : B.PrimesAboveP F.K} {M : L.Loc.Model 𝔈 v.K} (V : Vec.Vectors M .one) where
  G : Type
  [i₁ : CommGroup G] [i₂ : TopologicalSpace G] [i₃ : IsFiniteZpModule p G]
  π : v.K.fixingSubgroup →ₜ* G
  onto : Function.Surjective π
  univ : ∀ (H : Type) [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] (f : v.K.fixingSubgroup →ₜ* H), ∃ ψ : G →ₜ* H, ψ.comp π = f
  E : Edge p G
  S : Vec.Site v.K E
  π_eq : S.π = onUnits π
  units : ∀ g ∈ E.D, ∃ z : v.Kˣ, ‖z.1‖ = 1 ∧ S.π z = g
  Fr : Blk.Frame v.K
  D : Blk.Bd Fr
  κ : Emb p v.K → ℂ_[p]ˣ
  scales : CharacterCase.Scales Fr 𝔈.toRoots κ
  b : Bool → E.𝔸 (CompletedUnramifiedIntegers p v.K)
  pair : CharacterCase.IsPair D κ V S b
  H : CharacterCase.Halves D E π (CharacterCase.CharacterBoundary.unr v.K)
  e : Half v × Unit ≃ cmType v.K !t
  a : E.𝔸 (CompletedUnramifiedIntegers p v.K) →+* 𝔸 W (wildLev F).H
  a_of : ∀ g, a (algebraMap _ _ (of (CompletedUnramifiedIntegers p v.K) (π g))) = inc W _ (Det.taut W fixingCyclotomicCharacter (Det.lπ v) g)
  j : CompletedUnramifiedIntegers p v.K →+* W
  map_algebraMap_witt : ∀ w, a (algebraMap _ _ w) = algebraMap W _ (j w)
  a_le : ∀ x ∈ E.I (CompletedUnramifiedIntegers p v.K), a (algebraMap _ _ x) ∈ maximalIdeal _
  a_eq : ∃ f : Iwasawa (CompletedUnramifiedIntegers p v.K) G →+* 𝕀 W (wildLev F).H, IsLocalHom f ∧ (∀ x, a (algebraMap _ _ x) = inc W _ (f x)) ∧
    (∀ w, f (algebraMap _ _ w) = algebraMap W⟦X⟧ _ (.C (j w))) ∧ ∀ g, f (of _ (π g)) = Det.taut W fixingCyclotomicCharacter (Det.lπ v) g

attribute [instance] Loc.i₁ Loc.i₂ Loc.i₃
variable {t W} {M : ∀ v : B.PrimesAboveP F.K, L.Loc.Model 𝔈 v.K} {V : ∀ v, Vec.Vectors (M v) .one} (l : ∀ v, Loc t W (V v))

def halves : Conds B F Unit (𝔸 W (wildLev F).H) := fun v i => Form.map (l v).a (((l v).H.c ((l v).e i)).mapDomain (·, ()))

def xiLoc : Sys F W := fun S => glob (wildLev F) S (∏ v, (l v).a (Ring.inverse ((l v).b t))) * xi₁ (halves l) S

structure IsLoc [Ints p W] : Prop where
  wi : ∀ v w, Ints.e ((l v).j w) = w.1
  good : Det.Good t Ints.unr (1 : MatRep F.G Unit W) (halves l)

end ArtinAllFields.EF.MC.ExplicitLocalUnit
