import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import Gln.AnabelianGeometry.Foundations.Assembly.FiniteClasses.AbstractFrame

noncomputable section

namespace PadicSections
namespace G
namespace FrattiniFrame

open B LabelledGroupData

def frattiniSeries₂ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l : ℕ) :
    ℕ → Subgroup G
  | 0 => ⊤
  | j + 1 => (Subgroup.normalClosure ({x | ∃ y ∈ frattiniSeries₂ G l j, x = y ^ l} ∪
      {x | ∃ a ∈ frattiniSeries₂ G l j, ∃ c ∈ frattiniSeries₂ G l j, x = a * c * a⁻¹ * c⁻¹})).topologicalClosure

instance frattiniSeries_normal (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (l : ℕ) :
    ∀ j, (frattiniSeries₂ G l j).Normal
  | 0 => by rw [frattiniSeries₂]; infer_instance
  | _ + 1 => by
    rw [frattiniSeries₂]
    exact Subgroup.is_normal_topologicalClosure _

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

def labelledPlaces {n s : ℕ} (S : Fin n → HPlace k L) (P : Fin s → HPlace k L) : Set (HPlace k L) :=
  Set.range S ∪ Set.range P

def labAt {n s : ℕ} (S : Fin n → HPlace k L) (P : Fin s → HPlace k L) (i : ℕ) :
    Option (HPlace k L) :=
  if h : i < n then some (S ⟨i, h⟩) else if h' : i - n < s then some (P ⟨i - n, h'⟩) else none

def IsRes (l : ℕ) {S₀ S₁ : Set (HPlace k L)} (si : towerGaloisGroup₂ k L A l S₁) (ta : towerGaloisGroup₂ k L A l S₀) :
    Prop :=
  ∀ (y : twT k L A l S₀) (y' : twT k L A l S₁), (y' : A) = (y : A) →
    ((ta y : twT k L A l S₀) : A) = ((si y' : twT k L A l S₁) : A)

def res (l : ℕ) (S₀ S₁ : Set (HPlace k L)) : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S₀ :=
  open Classical in
  if h : ∃ f : towerGaloisGroup₂ k L A l S₁ →* towerGaloisGroup₂ k L A l S₀, ∀ si, IsRes l si (f si) then h.choose else 1

def IsCanonicalGeneratorAtLevel (l b : ℕ) {S : Set (HPlace k L)} (ze : k) (W : towerPlace k L A l S) (si : towerGaloisGroup₂ k L A l S) :
    Prop :=
  si ∈ twStab W ∧ ∀ V : HPlace k L, W.1.comap (algebraMap L _) = V.1 → ∀ t : L, IsUnif V t →
    ∀ (m : ℤ) (y : twT k L A l S), y ≠ 0 →
      W.1.valuation (y ^ (l ^ b) * algebraMap L _ t ^ (-m)) = 1 →
      W.1.valuation (si y / y - algebraMap L _ (algebraMap k L ze) ^ m) < 1


variable (k L A) in
def dat (l m b j : ℕ) {n s : ℕ} {Q : Type} [Group Q] (S : Fin n → HPlace k L)
    (nuS : towerGaloisGroup₂ k L A l (Set.range S) →* Q) (ze : k) (P : Fin s → HPlace k L) : Dat Q :=
  open Classical in
  let N := frattiniSeries₂ (towerGaloisGroup₂ k L A l (labelledPlaces S P)) l (max j m)
  let nuT := nuS.comp (res l (Set.range S) (labelledPlaces S P))
  { Gp := towerGaloisGroup₂ k L A l (labelledPlaces S P) ⧸ N
    stab := fun i => {H | ∃ V, labAt S P i = some V ∧ ∃ W : towerPlace k L A l (labelledPlaces S P),
      W.1.comap (algebraMap L _) = V.1 ∧ H = (twStab W).map (QuotientGroup.mk' N)}
    nu := if h : N ≤ nuT.ker then QuotientGroup.lift N nuT h else 1
    can := fun i => {x | ∃ V, labAt S P i = some V ∧ ∃ W : towerPlace k L A l (labelledPlaces S P),
      W.1.comap (algebraMap L _) = V.1 ∧ ∃ si, IsCanonicalGeneratorAtLevel l b ze W si ∧ x = QuotientGroup.mk' N si}
    rk := fun H =>
      letI : Algebra k (IntermediateField.fixedField (H.comap (QuotientGroup.mk' N))) :=
        ((algebraMap L (IntermediateField.fixedField (H.comap (QuotientGroup.mk' N)))).comp
          (algebraMap k L)).toAlgebra
      Nat.card (Pic0Tors k (IntermediateField.fixedField (H.comap (QuotientGroup.mk' N)))
        (ringChar k)) }

structure Fam where
  I : Type
  k : Type
  L : I → Type
  A : I → Type
  [fk : Field k]
  [fL : ∀ i, Field (L i)]
  [fA : ∀ i, Field (A i)]
  [akL : ∀ i, Algebra k (L i)]
  [aLA : ∀ i, Algebra (L i) (A i)]
  p : ℕ
  g : ℕ
  l : ℕ
  n : ℕ
  m : ℕ
  b : ℕ
  Q : Type
  [gQ : Group Q]
  S : ∀ i, Fin n → HPlace k (L i)
  nu : ∀ i, towerGaloisGroup₂ k (L i) (A i) l (Set.range (S i)) →* Q
  ze : I → k

attribute [instance] Fam.fk Fam.fL Fam.fA Fam.akL Fam.aLA Fam.gQ

variable (F : Fam)

def FamHyp : Prop :=
  IsAlgClosed F.k ∧ CharP F.k F.p ∧ PadicSections.V.IsAlgebraicOverFiniteField F.k ∧ F.l.Prime ∧ (F.l : F.k) ≠ 0 ∧
  ∀ i, IsFunField F.k (F.L i) ∧ IsGenus F.k (F.L i) (F.g : ℤ) ∧ Function.Injective (F.S i) ∧
    twHypS (Set.range (F.S i)) ∧ IsAlgClosed (F.A i) ∧ Algebra.IsAlgebraic (F.L i) (F.A i) ∧
    Function.Surjective (F.nu i) ∧
    (F.nu i).ker = frattiniSeries₂ (towerGaloisGroup₂ F.k (F.L i) (F.A i) F.l (Set.range (F.S i))) F.l F.m ∧
    IsPrimitiveRoot (F.ze i) (F.l ^ F.b)

structure MarkedFamilyMember where
  i : F.I
  s : ℕ
  P : Fin s → HPlace F.k (F.L i)
  inj : Function.Injective P
  off : ∀ a c, P a ≠ F.S i c

def Ext (o o' : MarkedFamilyMember F) : Prop :=
  ∃ (h : o'.i = o.i) (hs : o'.s = o.s + 1), ∀ a : Fin o.s,
    h ▸ o'.P (Fin.cast hs.symm a.castSucc) = o.P a

def objectDatum (j : ℕ) (o : MarkedFamilyMember F) : Dat F.Q :=
  dat F.k (F.L o.i) (F.A o.i) F.l F.m F.b j (F.S o.i) (F.nu o.i) (F.ze o.i) o.P

def frame (IsoL : (ℕ → MarkedFamilyMember F) → (ℕ → MarkedFamilyMember F) → Prop) (U : Ultrafilter ℕ) : FrameLevelRelation.Frame where
  O := MarkedFamilyMember F
  sz := MarkedFamilyMember.s
  Ext := Ext F
  Q := F.Q
  dat := objectDatum F
  IsoL := IsoL
  U := U
  m := F.m

theorem frame_extSz (IsoL : (ℕ → MarkedFamilyMember F) → (ℕ → MarkedFamilyMember F) → Prop) (U : Ultrafilter ℕ) :
    ∀ o x, (frame F IsoL U).Ext o x → (frame F IsoL U).sz x = (frame F IsoL U).sz o + 1 :=
  fun _ _ ⟨_, hs, _⟩ => hs

end FrattiniFrame
end G
end PadicSections
