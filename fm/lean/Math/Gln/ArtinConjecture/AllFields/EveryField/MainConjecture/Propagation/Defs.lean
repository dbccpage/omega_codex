import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Partition
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Crossing
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Projectors.PolynomialAction
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspLineDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation
open CategoryTheory IsLocalRing Sh _root_.ArtinAllFields.Cx
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {W A C : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (𝒪 : OrdTh E W) [CommRing A] [ArtinSoluble.CA.IsCNL A] [CommRing C] [ArtinSoluble.CA.IsCNL C] [Algebra A C] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  [∀ j, Algebra W (R j)] {x : StageRingProduct R →+* A}

def OccursModPrime {κ : Type*} {Y : ArtinAllFields.OperatorCalculus.Cx A} (op : κ → (Y ⟶ Y)) (j : ℤ) (𝒯 : Set (κ × C)) (𝔭 : Ideal C) [𝔭.IsPrime] : Prop :=
  letI g := algebraMap C 𝔭.ResidueField
  ∀ w : FreeAlgebra C 𝒯, (∀ i ≥ j, Sh.OperatorProjectors.act g (fun a : 𝒯 => Sh.OperatorProjectors.hm (g.comp (algebraMap A C)) i (op a.1.1)) w = 0) → FreeAlgebra.lift C (·.1.2) w ∈ 𝔭

def sub {N M : ℕ} {Λ : Type} [CommRing Λ] (y : Datum N Λ S) (ι : Fin M → Fin N) : Datum M Λ S :=
  ⟨y.δ ∘ ι, fun v k => (y.poly v %ₘ ∏ i, (.X - .C ((y.δ (ι i) v.φ).1 - 1))).coeff k, fun v => esym fun i => (y.δ (ι i) v.φ).1⟩

def OnZero (y : Datum 1 (StageRingProduct R) S) (i : StageIndex₂) (T : Oper 1 (R i.1) D.X (D.lev S i.2)) (c : R i.1) : Prop :=
  let H (T : Oper 1 (R i.1) D.X (D.lev S i.2)) := (HomologicalComplex.homologyMap (T.on (D.X.principalSeriesAt (R i.1) (D.lev S i.2) (D.stageCharacter₂ y i)) ∅) 0).hom
  ∀ z, (∀ v ∉ D.lev S i.2, z ∈ Module.End.maxGenEigenspace (H (.hecke _ _ v 1)) (-1)) → H T z = c • z

def Lowers (b : Bool) (y : Datum (n + 1 + 1) (StageRingProduct R) S) (T : D.Ops (n + 1 + 1) S R) (T' : D.Ops (n + 1) S R) : Prop :=
  ∃ (t : D.OperatorTensorSum (n + 1) 1 S R) (c : ℕ → StageRingProduct R), t.IsBdAt b y (sub y Fin.castSucc) (sub y fun _ : Fin 1 => Fin.last _) T ∧ (∀ s, D.Central (t.pick s)) ∧
    ∀ᶠ i in StageUltrafilter₃, T' i = t.comb c i ∧ ∀ a, OnZero D (sub y fun _ => Fin.last _) i (t.snd a i) (c a i)

def HasValue (s : StageRingProduct R) : ∀ n, List Bool → Datum (n + 1) (StageRingProduct R) S → D.Ops (n + 1) S R → Prop
  | 0, _, y, T => D.Central T ∧ ∀ᶠ i in StageUltrafilter₃, OnZero D y i (T i) (s i)
  | n + 1, e, y, T => ∃ T', Lowers D e.headI y T T' ∧ HasValue s n e.tail (sub y Fin.castSucc) T'

def lower (b : Bool) (y : Datum (n + 1 + 1) (StageRingProduct R) S) (𝒯 : Set (D.Ops (n + 1 + 1) S R × C)) : Set (D.Ops (n + 1) S R × C) := {a | ∃ T, (T, a.2) ∈ 𝒯 ∧ Lowers D b y T a.1}

variable (x)
def onFace (b : Bool) (y : Datum (n + 1 + 1) (StageRingProduct R) S) (T : D.Ops (n + 1 + 1) S R) :
    Limits.kernel (D.ordinaryRestriction x y (D.faces (n + 1) 1 S {b}) (D.faces (n + 1) 1 S ∅)) ⟶ Limits.kernel (D.ordinaryRestriction x y (D.faces (n + 1) 1 S {b}) (D.faces (n + 1) 1 S ∅)) :=
  Classical.epsilon fun f => f ≫ Limits.kernel.ι _ = Limits.kernel.ι _ ≫ D.patchedOperatorEnd x _ T y

section
variable (y : Datum (n + 1) (StageRingProduct R) S) (δ : ArtinAllFields.Pt (OO W) (S.Tor (n + 1)) A) (𝒯 : Set (D.Ops (n + 1) S R × C))

variable (C) in
structure AtSeed : Prop where
  large : S.Large
  ok : y.Ok
  nb : y.Numbered
  finite : ∀ j, Module.Finite W (R j)
  lim : Pat.IsLim StageUltrafilter₃ x
  under : y.Under x δ
  seed : S.IsSeedPt (δ.map (algebraMap A C)).centre
  chain : S.IsChain (S.ratios (δ.map (algebraMap A C)).centre)
  disc : IsUnit (algebraMap A C (x y.disc))
  tf : tors (OO W) _ ≤ RingHom.ker δ
  flat : ((algebraMap A (Localization.AtPrime ((maximalIdeal C).under A))).comp (Ideal.Quotient.lift _ δ tf)).Flat

def HeckeLike : Prop := ∀ v ∈ fixedPrimes F, v ∉ S.primes → ∀ k, ∃ t, (D.hecke _ S R v k, t) ∈ 𝒯 ∧
  t - algebraMap A C ((∏ i, (1 - Polynomial.C (δ.chr (S.glob i (S.toCl (Gal.frob v)))).1 * .X)).coeff k) ∈ maximalIdeal C

def KatzLike : Prop := ∀ l : S.LevelClassGroup → S.𝔸 (OO W) (n + 1), CyclicPatchedModules.IsLetter l →
  CyclicPatchedModules.integ ((Pat.real 𝒪.κ).tail (.id (S.Tor (n + 1))) le_rfl 0) l ∉ (δ.map (algebraMap A C)).centre →
  ∃ la t, D.Approx x (δ ∘ l) la ∧ (D.katz _ S (D.kr 𝒪) S la, t) ∈ 𝒯 ∧ IsUnit t
end

def contributingFamilies {N} (δ : ArtinAllFields.Pt (OO W) (S.Tor N) A) (𝔭 : Ideal C) : Set (S.Fam N) := {I | S.IsFamily I ∧ S.famIdeal (OO W) I ≤ (𝔭.under A).comap δ}

def Leads (𝔯 : Ideal C) : ∀ n, ArtinAllFields.Pt (OO W) (S.Tor (n + 1)) A → Ideal C → Prop
  | 0, _, 𝔭 => 𝔭 ≤ 𝔯
  | n + 1, δ, 𝔭 => contributingFamilies δ 𝔭 = ∅ ∧ ∃ 𝔦 ≥ 𝔭, 𝔦.IsPrime ∧ (p : C) ∉ 𝔦 ∧ contributingFamilies δ 𝔦 = Set.range (faceFam S _ (n + 1)) ∧ Leads 𝔯 n (δ.pull (S.trunc _)) 𝔦

end ArtinAllFields.EF.MC.MainConjecturePropagation
