import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyData
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.RootsOfUnityMarking
import Gln.AnabelianGeometry.Foundations.Assembly.FiniteClasses.RationalFamily

noncomputable section

namespace PadicSections
namespace G
namespace ProjectiveLineFamily

open B FrattiniFrame HR

variable {k' : Type} [Field k']

def placeOverPoint (x : Option k') (h : ∃ V : HPlace k' (RatFunc k'), OverPt x V) : HPlace k' (RatFunc k') :=
  h.choose

def castTowerGroup (l : ℕ) {S₀ S₁ : Set (HPlace k' (RatFunc k'))} (h : S₀ = S₁) :
    towerGaloisGroup₂ k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l S₀ →*
      towerGaloisGroup₂ k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l S₁ := by
  subst h; exact MonoidHom.id _

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

def Mem (F : MarkedFamilyData p l n π) (u : ValuationSubring (HE.Cl K)) : Prop :=
  u ∈ F.Fm.PL ∧ ∀ c, ∃ V : HPlace (kF (K := K) p) (RatFunc (kF (K := K) p)), OverPt (F.aK u c) V

variable (F : MarkedFamilyData p l n π) (m b : ℕ)

def GenusZeroFamily : Fam where
  I := {u // Mem F u}
  k := kF (K := K) p
  L := fun _ => RatFunc (kF (K := K) p)
  A := fun _ => AlgebraicClosure (RatFunc (kF (K := K) p))
  p := p
  g := 0
  l := l
  n := n
  m := m
  b := b
  Q := π.ker ⧸ frattiniSeries₂ π.ker l m
  S := fun u c => placeOverPoint (F.aK u.1 c) (u.2.2 c)
  nu := fun u =>
    open Classical in
    if h : Set.range (fun c => placeOverPoint (F.aK u.1 c) (u.2.2 c)) = ptS (F.aK u.1) then
      (QuotientGroup.mk' (frattiniSeries₂ π.ker l m)).comp
        ((F.al u.1).toMulEquiv.toMonoidHom.comp (castTowerGroup l h))
    else 1
  ze := fun u =>
    open Classical in
    if h : F.Fm.ze b u.1 ∈ kF (K := K) p then ⟨_, h⟩ else 1

structure IsObjectPoint {r : ℕ} (x : PlaceDegreeTuple K r) : Prop where
  mem : Mem F x.1
  cst : ∀ j, x.2.2 j ∈ kF (K := K) p
  pl : ∀ j, ∃ V : HPlace (kF (K := K) p) (RatFunc (kF (K := K) p)), OverPt (some ⟨x.2.2 j, cst j⟩) V
  inj : Function.Injective fun j => placeOverPoint _ (pl j)
  off : ∀ j c, placeOverPoint _ (pl j) ≠ placeOverPoint (F.aK x.1 c) (mem.2 c)

def ob {r : ℕ} (x : PlaceDegreeTuple K r) (h : IsObjectPoint F x) : MarkedFamilyMember (GenusZeroFamily F m b) where
  i := ⟨x.1, h.mem⟩
  s := r
  P := fun j => placeOverPoint _ (h.pl j)
  inj := h.inj
  off := h.off

def DatumPointsAreObjects : Prop :=
  ∀ c : Fin n → π.ker, IsValidFamilyData p l n π c F.Fm.PL F → ∀ r m b (x : PlaceDegreeTuple K r), x ∈ Dat F.Fm p r m b →
    IsObjectPoint F x

def SnocIsExtension : Prop :=
  ∀ r (x : PlaceDegreeTuple K r) (y : HE.Cl K) (h : IsObjectPoint F x) (h' : IsObjectPoint F (x.1, x.2.1, Fin.snoc x.2.2 y)),
    Ext (GenusZeroFamily F m b) (ob F m b x h) (ob F m b _ h')

theorem ob_eq_ob_replace_component {r : ℕ} (x : PlaceDegreeTuple K r) (d : ℕ) (h : IsObjectPoint F x) (h' : IsObjectPoint F (x.1, d, x.2.2)) :
    ob F m b x h = ob F m b (x.1, d, x.2.2) h' := rfl

def FamilySatisfiesHypotheses : Prop :=
  ∀ (c : Fin n → π.ker) (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K]
    (S : Set (ValuationSubring K)), Hyps p l n π c F.Fm.PL ka S → IsValidFamilyData p l n π c F.Fm.PL F →
    RootMarkingCompatible p l n π c F.Fm.PL F → ∀ m b, 1 ≤ b → FamilyTypeFiniteness.RationalFamilyHypotheses (GenusZeroFamily F m b)

def ObjectMapSurjective : Prop :=
  ∀ (c : Fin n → π.ker), IsValidFamilyData p l n π c F.Fm.PL F → ∀ m b (o : MarkedFamilyMember (GenusZeroFamily F m b)),
    ∃ (x : PlaceDegreeTuple K o.s) (h : IsObjectPoint F x), x ∈ Dat F.Fm p o.s m b ∧ ob F m b x h = o

def ExtensionsAreSnoc : Prop :=
  ∀ (c : Fin n → π.ker), IsValidFamilyData p l n π c F.Fm.PL F → ∀ m b r (x : PlaceDegreeTuple K r) (h : IsObjectPoint F x)
    (o' : MarkedFamilyMember (GenusZeroFamily F m b)), Ext (GenusZeroFamily F m b) (ob F m b x h) o' →
      ∃ (y : HE.Cl K) (h' : IsObjectPoint F (x.1, x.2.1, Fin.snoc x.2.2 y)), o' = ob F m b _ h'

def SnocObjectInjective : Prop :=
  ∀ m b r (x : PlaceDegreeTuple K r) (y y' : HE.Cl K) (h : IsObjectPoint F (x.1, x.2.1, Fin.snoc x.2.2 y))
    (h' : IsObjectPoint F (x.1, x.2.1, Fin.snoc x.2.2 y')), ob F m b _ h = ob F m b _ h' → y = y'

def MemIffMemPlaces : Prop :=
  ∀ (c : Fin n → π.ker), IsValidFamilyData p l n π c F.Fm.PL F → ∀ u, Mem F u ↔ u ∈ F.Fm.PL

end ProjectiveLineFamily
end G
end PadicSections
