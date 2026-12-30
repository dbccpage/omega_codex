import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Defs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.BasicTestDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.CoefficientDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.MatrixDefs
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open CategoryTheory _root_.ArtinAllFields.Cx Sh IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)
variable {p n M N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing A]
  (C : Ctx F W) (𝔯 : Rings p W) (f : 𝔯.Λ →+* A) (B : Blk n M C.D.K)

abbrev Rings.mod : (∀ i : StageIndex₂, ModuleCat.{0} (𝔯.R i.1)) ⥤ ModuleCat.{0} A := ArtinAllFields.OperatorCalculus.piMod ⋙ (ArtinAllFields.OperatorCalculus.tens (f.comp 𝔯.x)).F

namespace Ctx
variable (n M) in
abbrev StageRepresentationFamily := ∀ i : StageIndex₂, Rep.{0} (𝔯.R i.1) (GroupTimesTorus n M C.D.K)

variable {𝔯} (δ : Fin n → C.S.H →* (StageRingProduct 𝔯.R)ˣ) (y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S)

def Same (T T' : C.D.Ops N C.S 𝔯.R) : Prop := ∃ (s : ℕ) (c : Fin s → StageRingProduct 𝔯.R) (U : Fin s → C.D.Ops N C.S 𝔯.R), (∀ a, 𝔯.x (c a) = 0) ∧ ∀ i, T i = T' i + ∑ a, c a i • U a i

def low : C.StageRepresentationFamily n M 𝔯 ⥤ CyclicPatchedModules.Cx A := Functor.pi (fun i : StageIndex₂ => lowChainFunctor C.D.X (C.D.lev C.S i.2) B (C.D.stageCharacter₂ ⟨δ, 0, 0⟩ i)) ⋙ patchingFunctor (f.comp 𝔯.x)
def high (𝔈 : Set Bool) : C.StageRepresentationFamily n M 𝔯 ⥤ CyclicPatchedModules.Cx A := Functor.pi (fun i : StageIndex₂ => highChainFunctor C.D.X (C.D.lev C.S i.2) B (C.D.stageCharacter₂ y i) 𝔈) ⋙ patchingFunctor (f.comp 𝔯.x)
def edge : C.StageRepresentationFamily n M 𝔯 ⥤ CyclicPatchedModules.Cx A := Functor.pi (fun i : StageIndex₂ => highChainRestrictionKernel C.D.X (C.D.lev C.S i.2) B (C.D.stageCharacter₂ y i)) ⋙ patchingFunctor (f.comp 𝔯.x)
def incl : C.edge f B y ⟶ C.high f B y .univ := Functor.whiskerRight (NatTrans.pi fun _ => kerι _) _
def proj : C.high f B y .univ ⟶ C.high f B y {true} := Functor.whiskerRight (NatTrans.pi fun _ => highChainRestriction _ _ _ _) _
def lowOp (T : C.D.Ops n C.S 𝔯.R) : End (C.low f B δ) := Functor.whiskerRight (NatTrans.pi fun i => (T i).nat _ _) _
def highOp (𝔈) (T : C.D.Ops (n + 1) C.S 𝔯.R) : End (C.high f B y 𝔈) := Functor.whiskerRight (NatTrans.pi fun i => (T i).nat _ _) _
abbrev patchedBoundarySequence (V : C.StageRepresentationFamily n M 𝔯) : BoundarySequence A := ⟨(C.low f B (Fin.init y.δ)).obj V, _, _, _, (C.incl f B y).app V, (C.proj f B y).app V⟩

abbrev katzLetterEndomorphism (V : C.StageRepresentationFamily n M 𝔯) {T : F.Lev} (l : ClassGroupModTorsion T → 𝔯.Λ) : End ((C.low f B δ).obj V) := (C.lowOp f B δ (C.katz 𝔯 n l)).app V

variable {B} (𝔫 : NeatLevel p B)

def IsBasic (V : C.StageRepresentationFamily n M 𝔯) : Prop := ∀ i : StageIndex₂, 𝔫.IsBasic (C.D.lev C.S i.2) (V i)

def Faithful {O : Type} [CommRing O] (π : A →+* O) {h : ℕ} (v : DeepModulusLetter C.S 𝔯.Λ → Matrix (Fin h) (Fin h) O) : Prop := ∀ V, C.IsBasic 𝔫 V → ∀ P, evalWords π v P = 0 →
  CyclicPatchedModules.Null (RingHom.ker π) 0 (CyclicPatchedModules.mat (evalWords id (fun ν : DeepModulusLetter C.S 𝔯.Λ => C.katzLetterEndomorphism f B δ V ν.l) P : End _))

def Lifts (χ : F.G →* 𝔯.Λˣ) (ν : DeepModulusLetter C.S 𝔯.Λ) {T : F.Lev} (l : ClassGroupModTorsion T → 𝔯.Λ) : Prop := ∃ m k h, ν = ⟨T, m, k, h⟩ ∧ C.bd 𝔯 χ k = l

end Ctx

def derivativeLetter (T : F.Lev) (χ : F.G →* Aˣ) (η : F.G → ZMod p) (g : ClassGroupModTorsion T) : A := (η g.out).val * χ⁻¹ g.out

variable (G : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

def Rings.Grp (j : ℕ) : Type := MonoidAlgebra (𝔯.R j) (Pat.Qt G j)
instance (j) : CommRing (𝔯.Grp G j) := inferInstanceAs (CommRing (MonoidAlgebra _ _))
instance (j) [Algebra A (𝔯.R j)] : Algebra A (𝔯.Grp G j) := inferInstanceAs (Algebra A (MonoidAlgebra _ _))
instance (j) [Algebra A (𝔯.R j)] : IsScalarTower A (𝔯.R j) (𝔯.Grp G j) := inferInstanceAs (IsScalarTower A _ (MonoidAlgebra _ _))
instance (j) : Module.Free (𝔯.R j) (𝔯.Grp G j) := inferInstanceAs (Module.Free _ (MonoidAlgebra _ _))
instance (j) : Module.Finite (𝔯.R j) (𝔯.Grp G j) := inferInstanceAs (Module.Finite _ (MonoidAlgebra _ _))

def Rings.of : G →* StageRingProduct (𝔯.Grp G) := MonoidHom.pi fun i : StageIndex₂ => (MonoidAlgebra.of (𝔯.R i.1) (Pat.Qt G i.1)).comp (QuotientGroup.mk' _)

structure Rings.IwasawaLimitData where
  st : ∀ j, IsSt p (𝔯.Grp G j)
  x : StageRingProduct (𝔯.Grp G) →+* Iwasawa 𝔯.Λ G
  lim : Pat.IsLim StageUltrafilter₃ x
  const : ∀ a, algebraMap 𝔯.Λ _ (𝔯.x a) = x fun i => algebraMap (𝔯.R i.1) _ (a i)
  of : ∀ g, x (𝔯.of G g) = Iwasawa.of 𝔯.Λ g

variable {𝔯 G C}

abbrev Rings.IwasawaLimitData.rings (w : 𝔯.IwasawaLimitData G) : Rings p W := { R := 𝔯.Grp G, Λ := Iwasawa 𝔯.Λ G, cnl := {}, st := w.st, x := w.x, lim := w.lim }
def Rings.IwasawaLimitData.hom (w : 𝔯.IwasawaLimitData G) : 𝔯.Hom w.rings := ⟨fun i => IsScalarTower.toAlgHom W (𝔯.R i.1) (𝔯.Grp G i.1), algebraMap 𝔯.Λ (Iwasawa 𝔯.Λ G), w.const⟩

variable (𝔯 C) in
structure Disc (𝔒 : Type) [CommRing 𝔒] where
  w : 𝔯.IwasawaLimitData (ClassGroupModTorsion C.S)
  f : 𝔯.Λ →+* 𝔒
  g : w.rings.Λ →+* DiscRing₂ 𝔒
  const : ∀ a, g (algebraMap 𝔯.Λ (Iwasawa 𝔯.Λ (ClassGroupModTorsion C.S)) a) = .C (f a)
  origin : ∀ a : ClassGroupModTorsion C.S, (g (Iwasawa.of 𝔯.Λ a)).constantCoeff = 1

def Rings.IwasawaLimitData.datum (w : 𝔯.IwasawaLimitData (ClassGroupModTorsion C.S)) (y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S) : Datum (n + 1) (StageRingProduct w.rings.R) C.S :=
  ⟨Fin.snoc (Fin.init (y.map w.hom.sq).δ) ((y.map w.hom.sq).δ (.last n) / (𝔯.of (ClassGroupModTorsion C.S)).toHomUnits.comp ((ClassGroupModTorsion.mk C.S).comp C.S.art).toMonoidHom), 0, 0⟩

namespace Disc
variable {𝔒 : Type} [CommRing 𝔒] (𝔡 : Disc C 𝔯 𝔒) (y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S) (π : Tower M C.D.K 𝔯.R) (𝔈 : Set Bool)

def test : Tower M C.D.K 𝔡.w.rings.R := fun i => (onComplexes (baseChangeRep (𝔯.Grp (ClassGroupModTorsion C.S) i.1))).obj (π i)
abbrev cx : CyclicPatchedModules.Cx (DiscRing₂ 𝔒) := (C.D.bcx (𝔡.g.comp 𝔡.w.rings.x) (C.D.faces n 1 C.S 𝔈) (𝔡.w.datum y) (up B)).obj (𝔡.test π)
def op (ν : DeepModulusLetter C.S 𝔡.w.rings.Λ) : End (𝔡.cx B y π 𝔈) := (C.D.blockPatchedOperator _ _ (C.katz 𝔡.w.rings _ ν.l) _ _).app _
def proj : 𝔡.cx B y π .univ ⟶ 𝔡.cx B y π {true} := (patchRes _ _ _ _ fun _ => allow_le _ _ (Set.subset_univ _)).app _

end Disc

def Step.Inner (P : Step C 𝔯 n M) {L O 𝔅 : Type} [CommRing L] [CommRing O] [Ring 𝔅] [Algebra O 𝔅] (x : 𝔯.Λ →+* L) (a : A →+* L) (f : A →+* O) (v : DeepModulusLetter C.S 𝔯.Λ → 𝔅) : Prop :=
  ∀ Q, P.Drops x (evalWords a (fun ν : DeepModulusLetter C.S 𝔯.Λ => P.op x ⊥ (C.katz 𝔯 _ ν.l)) Q) → evalWords f v Q = 0

end ArtinAllFields.EF.BlockStep₂
