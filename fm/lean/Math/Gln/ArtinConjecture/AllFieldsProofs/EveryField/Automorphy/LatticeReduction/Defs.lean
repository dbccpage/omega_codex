import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Assembly.Statements
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.LatticeReduction.AbsenceOfCharacter
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.AlgebraicModule
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An CategoryTheory MonoidalCategory
open ArtinSoluble ArtinSoluble.L

section defs
variable {p : ℕ} [Fact p.Prime] {D : Setting p} (𝔫 : Sh.Num D.K) (S : D.K.Lev)

def towerHeckeOperator {R : ℕ → Type} [∀ j, CommRing (R j)] (x : Sh.StageRingProduct R →+* PadicAlgCl p) (Tw : Sh.Tower D.N 𝔫.K R) (k : FixedTameHeckeIndex S) :
    End ((𝔫.cx S x ⊥).obj Tw) :=
  (𝔫.op x ⊥ (𝔫.hecke D.N S R (D.K.prime (Place.ofQ p k.1.1)) k.2)).app Tw

def IsAbsentFromTowerComplex {R : ℕ → Type} [∀ j, CommRing (R j)] (x : Sh.StageRingProduct R →+* PadicAlgCl p) (Tw : Sh.Tower D.N 𝔫.K R)
    (ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)) : Prop :=
  Absent ((𝔫.cx S x ⊥).obj Tw) (FreeAlgebra.lift (PadicAlgCl p) (towerHeckeOperator 𝔫 S x Tw)) (FreeAlgebra.lift (PadicAlgCl p) (θx S ρ))

def wildPatchedComplex {R : ℕ → Type} [∀ j, CommRing (R j)] (x : Sh.StageRingProduct R →+* PadicAlgCl p) : Sh.Tower D.N 𝔫.K R ⥤ ArtinAllFields.OperatorCalculus.Cx (PadicAlgCl p) :=
  Sh.patch 𝔫.X (fun _ => ArtinAllFields.Cx.wild p 𝔫.K) x (fun i => Sh.idRel D.N (R i.1) (ArtinAllFields.Cx.wild p 𝔫.K)) ⊥

def heckeW {R : ℕ → Type} [∀ j, CommRing (R j)] (x : Sh.StageRingProduct R →+* PadicAlgCl p) (Tw : Sh.Tower D.N 𝔫.K R) (k : FixedTameHeckeIndex S) :
    End ((wildPatchedComplex 𝔫 x).obj Tw) :=
  (Sh.patchOp 𝔫.X (fun _ => ArtinAllFields.Cx.wild p 𝔫.K) x (fun i => Sh.idRel D.N (R i.1) (ArtinAllFields.Cx.wild p 𝔫.K)) ⊥
    (fun _ => Sh.Oper.hecke 𝔫.X (ArtinAllFields.Cx.wild p 𝔫.K) (Sh.FieldType₂.under 𝔫.fld k.1.1) k.2)).app Tw

def IsAbsentAtWildLevel {R : ℕ → Type} [∀ j, CommRing (R j)] (x : Sh.StageRingProduct R →+* PadicAlgCl p) (Tw : Sh.Tower D.N 𝔫.K R)
    (ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)) : Prop :=
  Absent ((wildPatchedComplex 𝔫 x).obj Tw) (FreeAlgebra.lift (PadicAlgCl p) (heckeW 𝔫 S x Tw)) (FreeAlgebra.lift (PadicAlgCl p) (θx S ρ))

variable (V : Block D 𝔫) {δ : Chars D (PadicAlgCl p)} {ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)}
  {η : RankInduction₂.TamePrime D.K → Fin D.N → PadicAlgCl p}

def TwWhole (L : V.Lift S δ ρ η) (𝒱' : Loc.Weight D.N) : Sh.Tower D.N 𝔫.K (Sh.TruncatedStageRing L.B) := fun i =>
  Sh.one.obj (V.ind (V.alg' 𝒱' fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B i.1)).comp (L.j u)) ⊗
    Sh.ps 𝔫.X (ArtinAllFields.Cx.wild p 𝔫.K \ V.set) (𝔫.stageCharacter₂ L.y.st i))

def kOff (V' : An.Places p 𝔫.K) : V'.ι → ℤ := fun u => cond (V'.s u) V.𝒱.shift V.𝒱.low

def TwTest (L : V.Lift S δ ρ η) (𝒱' : Loc.Weight D.N) (V' : An.Places p 𝔫.K) (jB : ∀ u, NormalClosureIntegers (V'.𝒦 u) →+* L.B)
    (aa : ∀ i : Sh.StageIndex₂, V'.ι → Fin D.N → (Sh.TruncatedStageRing L.B i.1)ˣ) : Sh.Tower D.N 𝔫.K (Sh.TruncatedStageRing L.B) := fun i =>
  (Sh.onComplexes (tensorLeft (V.ind (V.alg' 𝒱' fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B i.1)).comp (L.j u))))).obj
    (V'.test (V'.alg V.𝒱 (kOff 𝔫 V V') fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B i.1)).comp (jB u)) 0 (V'.ordRoots V.𝒱 (aa i)))

def TwInd (L : V.Lift S δ ρ η) (𝒱' : Loc.Weight D.N) (V' : An.Places p 𝔫.K) (jB : ∀ u, NormalClosureIntegers (V'.𝒦 u) →+* L.B) :
    Sh.Tower D.N 𝔫.K (Sh.TruncatedStageRing L.B) := fun i =>
  Sh.one.obj (V.ind (V.alg' 𝒱' fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B i.1)).comp (L.j u)) ⊗
    V'.ind (V'.alg V.𝒱 (kOff 𝔫 V V') fun u => (algebraMap L.B (Sh.TruncatedStageRing L.B i.1)).comp (jB u)))
end defs

section lat
variable {p : ℕ} [Fact p.Prime] {D : Setting p} (𝔫 : Sh.Num D.K)

def LatTw {E : PField p} (B : EveryFieldAutomorphy.Dom E) (J : Subgroup (ArtinAllFields.Cx.GA 𝔫.K D.N)) (Ws : ∀ j, Rep.{0} (Sh.TruncatedStageRing B j) J) :
    Sh.Tower D.N 𝔫.K (Sh.TruncatedStageRing B) := fun i =>
  Sh.one.obj ((Sh.compactInductionFunctor (Sh.TruncatedStageRing B i.1) (ArtinAllFields.Cx.wild p 𝔫.K) J).obj (Ws i.1))

def LatAbsent (S : D.K.Lev) {E : PField p} (B : EveryFieldAutomorphy.Dom E) (b : B.Pt) (xP : Sh.StageRingProduct (Sh.TruncatedStageRing B) →+* PadicAlgCl p)
    (ι : PadicAlgCl p ≃+* ℂ) (ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)) : Prop :=
  ∀ (J : Subgroup (ArtinAllFields.Cx.GA (UnderlyingNumberField 𝔫) D.N)), Sh.IsCompactOpenSubgroupAt (ArtinAllFields.Cx.wild p (UnderlyingNumberField 𝔫)) J →
    ∀ (W₀ : Rep.{0} B J), Module.Free B W₀ → Module.Finite B W₀ →
    ∀ (Wc : Rep.{0} ℂ J) (wc : Sh.Semi ((ι : PadicAlgCl p →+* ℂ).comp b.f) W₀ Wc), Sh.IsBC wc.f → AlgAt 𝔫 ι J Wc →
    ∀ (Ws : ∀ j, Rep.{0} (Sh.TruncatedStageRing B j) J) (ws : ∀ j, Sh.Semi (algebraMap B (Sh.TruncatedStageRing B j)) W₀ (Ws j)),
    (∀ j, Sh.IsBC (ws j).f) → IsAbsentAtWildLevel 𝔫 S xP (LatTw 𝔫 B J Ws) ρ
end lat

def Step1L : Prop := ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (V : Block D 𝔫) (S : D.K.Lev),
  S.IsDeep → ∀ (𝒱' : Loc.Weight D.N) (δ : Chars D (PadicAlgCl p)) (x : D.K.G → ArtinAllFields.Gal.Mat (2 * D.b) (PadicAlgCl p)),
  IsLiftQ x → (∀ g ∈ inertiaOff D.K.G (pPlaces p), x g = 1) →
  (∀ v g, g.1.1 ∈ v.1.1.place.I → ∀ i, δ v g i = toQ (D.K.ε g.1) ^ if ArtinAllFields.Gal.up v.1.1 then D.h i else -D.h i) →
  ∀ (L : V.Lift S δ x 0), IsConst V L → L.HeckePolynomialsOccur (πΨ V 𝒱' L) → ∀ ι : PadicAlgCl p ≃+* ℂ, (∀ a, D.B.ι (ι a) = a) →
  LatAbsent 𝔫 S L.B L.b (L.f.comp (Sh.lim L.B)) ι x → AbsentP V L 𝒱'

def Step2L : Prop := W3 → ∀ (p : ℕ) [Fact p.Prime] (D : Setting p) (𝔫 : Sh.Num D.K) (S : D.K.Lev)
  (ι : PadicAlgCl p ≃+* ℂ) (x : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)), AbsentY 𝔫 S ι x →
  ∀ (E : PField p) (B : EveryFieldAutomorphy.Dom E) (b : B.Pt) (xP : Sh.StageRingProduct (Sh.TruncatedStageRing B) →+* PadicAlgCl p),
  Function.Bijective (algebraMap (IntegerSubring₂ E) B) → (∀ a, xP (Sh.red B fun _ => a) = b.f a) → LatAbsent 𝔫 S B b xP ι x

def Step12J : Prop := Step1L → Step2L → ArtinAllFieldsProofs.EfAuto.Step12

end ArtinAllFieldsProofs.EfAuto.AlgebraicModule
