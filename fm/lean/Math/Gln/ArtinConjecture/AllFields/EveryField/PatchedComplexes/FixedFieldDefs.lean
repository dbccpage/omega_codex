import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PatchingDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.LocalGenerators
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory Polynomial IsLocalRing Filter _root_.ArtinAllFields.Cx
open ArtinSoluble hiding eps
variable {p N M : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {Λ A : Type} [CommRing Λ] [CommRing A]

section
variable {ι : Type} {𝒞 𝒟 : Type*} [Category 𝒞] [Preadditive 𝒞] [Category 𝒟]

def commOr {V : 𝒞} (U : ι → (V ⟶ V)) : ι → (V ⟶ V) := if ∀ a b, U a ≫ U b = U b ≫ U a then U else 0

theorem commOr_comm {V : 𝒞} (U : ι → (V ⟶ V)) (a b) : commOr U a ≫ commOr U b = commOr U b ≫ commOr U a := by
  unfold commOr; split_ifs with h; exacts [h a b, rfl]

def Kos.ofNat [Linear Λ 𝒞] {Φ : 𝒟 ⥤ CochainComplex 𝒞 ℤ} (U : ι → (Φ ⟶ Φ)) (c : ∀ a b, U a ≫ U b = U b ≫ U a) (s : ι → Λ) : 𝒟 ⥤ Kos ι 𝒞 where
  obj V := ⟨Φ.obj V, fun a => (U a).app V - s a • 𝟙 _, fun a b => by
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id, ← NatTrans.comp_app, c a b]
    module⟩
  map f := ⟨Φ.map f, by simp⟩
  map_id _ := Subtype.ext (Φ.map_id _)
  map_comp _ _ := Subtype.ext (Φ.map_comp _ _)
end

def FieldType₂ (K : IntermediateField ℚ Qb) : Type := K
instance (K) : Field (FieldType₂ K) := inferInstanceAs (Field K)
instance (K : IntermediateField ℚ Qb) [NumberField K] : NumberField (FieldType₂ K) := inferInstanceAs (NumberField K)

def FieldType₂.under (K : IntermediateField ℚ Qb) [NumberField K] (P : QPlace) : Pl (FieldType₂ K) := C.Zeta.pl K P

def IsWeil {K : IntermediateField ℚ Qb} [NumberField K] (P : QPlace) (g : GQ) (a : (Af (FieldType₂ K))ˣ) : Prop :=
  part {FieldType₂.under K P} a = a ∧ ∃ w : (Z.PadicHeckeCharacter.pt K P).W, w.1 = g ∧ ev (FieldType₂.under K P) a.val = (Z.PadicHeckeCharacter.recip K P w).val

abbrev Tame (S : F.Lev) : Type := {v : S.primes // ¬ Gal.Wild v.1}
def Tame.φ {S : F.Lev} (v : Tame S) : S.H := S.loc v.1.1.place (Gal.frob v.1.1)
def Tame.τ {S : F.Lev} (v : Tame S) : S.H := S.loc v.1.1.place (Gal.tau v.1.1)

variable (F) in
structure Num where
  fld : IntermediateField ℚ Qb
  [nf : NumberField fld]
  eq : F.K = LimitField.ofField p fld
  X : Side p (FieldType₂ fld)
  mem_P : ∀ P, FieldType₂.under fld P ∈ X.P ↔ Place.ofQ p P ∈ E.P
  gen : F.Prime → ℕ → Gen (FieldType₂ fld)
  gen_seq : ∀ P : ℕ → QPlace, ∀ᶠ m in NatHyperfilter, (gen (F.prime (.ofSeq p P)) m).w = FieldType₂.under fld (P m)
  gen_const : ∀ P m, (gen (F.prime (.ofQ p P)) m).w = FieldType₂.under fld P
  valid : ∀ v, ¬ Gal.Wild v → ∀ m, (gen v m).Valid p
  lim : ∀ S : F.Lev, (ℕ → (Af (FieldType₂ fld))ˣ) →* S.H
  lim_one : ∀ S a, (∀ v ∈ S.primes, ∀ᶠ m in NatHyperfilter, part {(gen v m).w} (a m) = 1) → lim S a = 1
  lim_weil : ∀ S P g a, (∀ m, IsWeil (P m) (g m) (a m)) → lim S a = S.loc (.ofSeq p P) (ofSeq p g)
  lim_ϖ : ∀ S (v : Tame S), lim S (fun m => (gen v m).ϖ) = v.φ
  lim_τ : ∀ S (v : Tame S), lim S (fun m => (gen v m).τ) = v.τ

attribute [instance] Num.nf
variable (D : Num F) (S : F.Lev)

variable (N Λ) in
@[ext] structure Datum where
  δ : Fin N → S.H →* Λˣ
  η : Tame S → Fin N → Λ
  s : Tame S → Fin N → Λ

namespace Datum
variable {S} (y : Datum N Λ S)
def map (f : Λ →+* A) : Datum N A S := ⟨fun i => (Units.map f.toMonoidHom).comp (y.δ i), fun v => f ∘ y.η v, fun v => f ∘ y.s v⟩
def poly (v : Tame S) : Λ[X] := ∑ i, Polynomial.C (y.η v i) * X ^ i.1
def disc : Λ := Sh.disc fun (v : Tame S) i => (y.δ i v.φ : Λ)

structure Small : Prop where
  δ : ∀ i h, ¬ IsUnit ((y.δ i h : Λ) - 1)
  η : ∀ v i, ¬ IsUnit (y.η v i)

structure Numbered : Prop where
  s : ∀ v, y.s v = esym fun i => (y.δ i v.φ : Λ)
  τ : ∀ v i, (y.δ i v.τ : Λ) = 1 + (y.poly v).eval ((y.δ i v.φ : Λ) - 1)

abbrev st [IsLocalRing Λ] : Datum N (StageRingProduct (TruncatedStageRing Λ)) S := y.map (algebraMap _ _)

variable {R : ℕ → Type} [∀ j, CommRing (R j)] (y : Datum N (StageRingProduct R) S)
abbrev at_ (i : StageIndex₂) : Datum N (R i.1) S := y.map (Pi.evalRingHom _ i)

structure Ok : Prop where
  deep : S.IsDeep
  ring : ∀ j, IsSt p (R j)
  small : ∀ i, (y.at_ i).Small
end Datum

namespace Num
abbrev K : Type := FieldType₂ D.fld
abbrev pl (v : F.Prime) (m : ℕ) : Pl D.K := (D.gen v m).w
def lev (m : ℕ) : Set (Pl D.K) := (D.pl · m) '' S.primes
def under (V : Set (Place p)) : Set (Pl D.K) := FieldType₂.under D.fld '' {P | .ofQ p P ∈ V}
def toH : (Af D.K)ˣ →* S.H := (D.lim S).comp ((Pi.constMonoidHom ℕ _).comp (part (wild p D.K)))

variable {S}

structure IsChr (χ : S.H →* Λˣ) (m : ℕ) (χ' : (Af D.K)ˣ →* Λˣ) : Prop where
  at_ : ∀ a, χ' (part (D.lev S m) a) = χ' a
  order : ∃ k : ℕ, χ' ^ p ^ k = 1
  wild : ∀ a, χ' (part (wild p D.K) a) = χ (D.toH S a)
  ϖ : ∀ v : Tame S, χ' (D.gen v m).ϖ = χ v.φ
  τ : ∀ v : Tame S, χ' (D.gen v m).τ = χ v.τ

def chr (χ : S.H →* Λˣ) (m : ℕ) : (Af D.K)ˣ →* Λˣ := if h : ∃ χ', D.IsChr χ m χ' then h.choose else χ.comp (D.toH S)

variable (S N) (R : ℕ → Type) [∀ j, CommRing (R j)]

abbrev Ops := ∀ i : StageIndex₂, Oper N (R i.1) D.X (D.lev S i.2)

def hecke (v : F.Prime) (k : ℕ) : D.Ops N S R := fun i => Oper.hecke _ _ (D.pl v i.2) k

variable {N R} (x : StageRingProduct R →+* A) (𝒜 : ℕ → Set (Pos D.K))

def cx : Tower N D.K R ⥤ ArtinAllFields.OperatorCalculus.Cx A := patch D.X (D.lev S) x (fun i => idRel N _ (D.lev S i.2)) 𝒜

variable {S} (T : D.Ops N S R) (y : Datum N (StageRingProduct R) S)

def op : End (D.cx (N := N) S x 𝒜) := patchOp _ _ x _ 𝒜 T

def chartMod (i : StageIndex₂) : Rep.{0} (R i.1) (GA D.K N) := chart p N (fun v : Tame S => D.gen v i.2) (y.at_ i).poly

def charted : Tower N D.K R ⥤ Tower N D.K R := Functor.pi fun i => onComplexes (tensorRight (D.chartMod y i))

def symMod (i : StageIndex₂) : Tame S × Fin N → (D.chartMod y i ⟶ D.chartMod y i) := commOr fun a => chartT p N _ _ a.1 a.2

def symAt (i : StageIndex₂) (a : Tame S × Fin N) : onComplexes (tensorRight (D.chartMod y i)) ⟶ onComplexes (tensorRight (D.chartMod y i)) :=
  NatTrans.mapHomologicalComplex ((tensoringRight _).map (D.symMod y i a)) _

theorem symAt_comm (i a b) : D.symAt y i a ≫ D.symAt y i b = D.symAt y i b ≫ D.symAt y i a := by
  refine NatTrans.ext (funext fun V => HomologicalComplex.hom_ext _ _ fun k => ?_)
  exact (MonoidalCategory.whiskerLeft_comp (V.X k) (D.symMod y i a) (D.symMod y i b)).symm.trans
    ((congrArg _ (commOr_comm _ a b)).trans (MonoidalCategory.whiskerLeft_comp (V.X k) (D.symMod y i b) (D.symMod y i a)))

def sym (a : Tame S × Fin N) : D.charted y ⟶ D.charted y := NatTrans.pi fun i => D.symAt y i a

def sharp : Tower N D.K R ⥤ Tower N D.K R := Functor.pi fun i => Kos.ofNat (D.symAt y i) (D.symAt_comm y i) (fun a => y.s a.1 a.2 i) ⋙ kos

def stageCharacter₂ (i : StageIndex₂) (k : Fin N) : (Af D.K)ˣ →* (R i.1)ˣ := D.chr ((y.at_ i).δ k) i.2

variable [∀ j, Algebra ℤ_[p] (R j)] (B : Blk N M D.K)

def ordWild : Tower N D.K R := fun i => one.obj (ps D.X (wild p _) (D.stageCharacter₂ y i))

def blkWild : Tower M D.K R ⥤ Tower N D.K R := Functor.pi fun i => onComplexes (par D.X (wild p _) (D.stageCharacter₂ y i) B)

def bcx : Tower M D.K R ⥤ ArtinAllFields.OperatorCalculus.Cx A := patch D.X (D.lev S) x (fun i => parRel D.X (D.lev S i.2) (D.stageCharacter₂ y i) B) 𝒜

def blockPatchedOperator : End (D.bcx x 𝒜 y B) := patchOp _ _ x _ 𝒜 T

def patchedFlagComplex : ArtinAllFields.OperatorCalculus.Cx A := (patchingFunctor x).obj fun i => functionChainComplex D.X (D.lev S i.2) (D.X.principalSeriesAt (R i.1) (D.lev S i.2) (D.stageCharacter₂ y i)) (𝒜 i.2)

def patchedOperatorEnd : End (D.patchedFlagComplex x 𝒜 y) := (patchingFunctor x).map fun i => (T i).on _ _

end ArtinAllFields.EF.Sh.Num
