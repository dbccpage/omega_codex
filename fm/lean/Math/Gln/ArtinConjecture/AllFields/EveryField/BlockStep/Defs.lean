import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.XiMeasureDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ComplexComparison
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.NegligibleStrata
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BoundaryValueDefs
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open CategoryTheory _root_.ArtinAllFields.Cx Sh
open ArtinSoluble (Iwasawa)
variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing A]

variable (F W) in
structure Ctx where
  D : Num F
  th : OrdTh E W
  S : F.Lev
  f1 : F.F1
  large : S.Large
  deep : S.IsDeep

variable (p W) in
structure Rings where
  (R : ℕ → Type) (Λ : Type)
  [ring : ∀ j, CommRing (R j)] [zp : ∀ j, Algebra ℤ_[p] (R j)] [alg : ∀ j, Algebra W (R j)] [st : ∀ j, IsSt p (R j)]
  [ring' : CommRing Λ] [cnl : ArtinSoluble.CA.IsCNL Λ] [pc : ArtinSoluble.PComplete p Λ]
  x : StageRingProduct R →+* Λ
  lim : Pat.IsLim StageUltrafilter₃ x
attribute [instance] Rings.ring Rings.zp Rings.alg Rings.st Rings.ring' Rings.cnl Rings.pc

structure Rings.Hom (𝔯 𝔯' : Rings p W) where
  φ : ∀ i : StageIndex₂, 𝔯.R i.1 →ₐ[W] 𝔯'.R i.1
  f : 𝔯.Λ →+* 𝔯'.Λ
  comm : ∀ a, f (𝔯.x a) = 𝔯'.x fun i => φ i (a i)

def Rings.Hom.sq {𝔯 𝔯' : Rings p W} (φ : 𝔯.Hom 𝔯') : StageRingProduct 𝔯.R →+* StageRingProduct 𝔯'.R := RingHom.pi fun i => (φ.φ i).toRingHom.comp (Pi.evalRingHom _ i)

variable (C : Ctx F W) (𝔯 : Rings p W) (n M : ℕ) {T : F.Lev}

def Ctx.katz (l : ClassGroupModTorsion T → 𝔯.Λ) : C.D.Ops n C.S 𝔯.R := C.D.katz n C.S (C.D.kr C.th) T (Classical.epsilon (C.D.Approx 𝔯.x (l ∘ ClassGroupModTorsion.mk T)))

variable (T) in
def Ctx.zeta : Iwasawa 𝔯.Λ (ClassGroupModTorsion T) := Classical.epsilon fun ζ => ∃ o : OO W →+* 𝔯.Λ, (∀ w, o (Pat.ultraLimitHom W w) = 𝔯.x fun i => algebraMap W _ (w i)) ∧
  ζ = Iwasawa.mapCoeff _ o (Iwasawa.push _ (ClassGroupModTorsion.mk T) ((Pat.real C.th.κ).katz T))

def Ctx.bd (χ : F.G →* 𝔯.Λˣ) (l : ClassGroupModTorsion T → 𝔯.Λ) (g : ClassGroupModTorsion T) : 𝔯.Λ := CyclicPatchedModules.integ (C.zeta 𝔯 T) fun h => l (g * h) * χ h.out

variable {n M} in
abbrev up {K : Type} [Field K] [NumberField K] (B : Blk n M K) : Blk (n + 1) M K := ⟨B.V, B.o, fun v => (B.le v).trans n.le_succ⟩

variable {n} in
def lastChr {S : F.Lev} (y : Datum (n + 1) A S) : F.G →* Aˣ := (y.δ (.last n)).comp (S.sec.comp S.toCl).toMonoidHom

structure Step where
  y : Datum (n + 1) (StageRingProduct 𝔯.R) C.S
  B : Blk n M C.D.K
  π : Tower M C.D.K 𝔯.R
  pos : n ≠ 0
  ok : y.Ok
  nb : y.Numbered
  tors : ∀ a, IsOfFinOrder a → y.δ (.last n) a = 1
  wild : B.V ⊆ wild p _
  test : IsTest p B.V π
  slope : ∃ c, IsSlope p B.V (p ^ c) π

namespace Step
variable {C 𝔯 n M} (P : Step C 𝔯 n M) (f : 𝔯.Λ →+* A) (𝒜 𝒜' : ℕ → Set (Pos C.D.K))

abbrev at_ : Datum (n + 1) A C.S := P.y.map (f.comp 𝔯.x)
abbrev cx : ArtinAllFields.OperatorCalculus.Cx A := (C.D.bcx (f.comp 𝔯.x) 𝒜 P.y (up P.B)).obj P.π
def op (T : C.D.Ops (n + 1) C.S 𝔯.R) : End (P.cx f 𝒜) := (C.D.blockPatchedOperator _ 𝒜 T P.y (up P.B)).app P.π
def res (le : 𝒜' ≤ 𝒜) : P.cx f 𝒜 ⟶ P.cx f 𝒜' := (patchRes _ _ _ _ le).app P.π

structure Clear : Prop where
  char : (p : A) = 0
  disc : (P.at_ f).disc ≠ 0
  glob : ∀ a ∈ C.S.U, (P.at_ f).δ (.last n) a = 1
  strata : ∀ I : C.S.Fam (n + 1), (∀ v, (I v).card = 1) ∨ (∀ v, (I v).card = n) → (∃ u v, .last n ∈ I u ∧ .last n ∉ I v) →
    C.D.Negligible (P.at_ ((algebraMap A (FractionRing A)).comp f)) (up P.B) I

def KillsEnds (w : C.D.Ops (n + 1) C.S 𝔯.R →₀ A) : Prop := ∀ b le k v, let r := P.res f (C.D.faces n 1 C.S {b}) (C.D.faces n 1 C.S ∅) le
  (r.f k).hom v = 0 → ((P.cx f _).d k (k + 1)).hom v = 0 → ∃ u, (r.f _).hom u = 0 ∧ ((P.cx f _).d (k - 1) k).hom u = ((evalLetters id (P.op f _) w).f k).hom v

def Drops (z : End (P.cx f ⊥)) : Prop := ∀ w, P.KillsEnds f w → ∀ k, IsNilpotent (HomologicalComplex.homologyMap (z * evalLetters id (P.op f ⊥) w : End _) k).hom

end ArtinAllFields.EF.BlockStep₂.Step
