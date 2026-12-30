import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Existence

noncomputable section

namespace PadicSections
namespace G
namespace MoebiusChainField

open GenusZeroSpecialisation HR SpecialisationDatum SpecialisationGaussData

variable {k : Type} [Field k]

def moebiusCoordinate (al be : Option k) (y : AlgebraicClosure (RatFunc k)) : AlgebraicClosure (RatFunc k) :=
  match al, be with
  | some a, some b => (y - algebraMap k _ a) / (y - algebraMap k _ b)
  | some a, none => y - algebraMap k _ a
  | none, some b => 1 / (y - algebraMap k _ b)
  | none, none => y

open Classical in
def moebiusPoint (al be : Option k) (s : Option k) : Option k :=
  match al, be, s with
  | some a, some b, some c => if c = b then none else some ((c - a) / (c - b))
  | some _, some _, none => some 1
  | some a, none, some c => some (c - a)
  | some _, none, none => none
  | none, some b, some c => if c = b then none else some (1 / (c - b))
  | none, some _, none => some 0
  | none, none, s => s

def ovr (l : ℕ) (al be : Option k) (S : Set (Option k)) : Set (Option k) :=
  {z0 | (z0 = none ∧ ∃ s ∈ S, moebiusPoint al be s = none) ∨
    ∃ c : k, z0 = some c ∧ ∃ s ∈ S, moebiusPoint al be s = some (c ^ l)}

inductive Chain (l : ℕ) {n : ℕ} (a : Fin n → Option k) :
    AlgebraicClosure (RatFunc k) → Set (Option k) → Prop
  | base : Chain l a (algebraMap (RatFunc k) _ RatFunc.X) (Set.range a)
  | step {y z : AlgebraicClosure (RatFunc k)} {S : Set (Option k)} {al be : Option k} :
      Chain l a y S → al ∈ S → be ∈ S → al ≠ be → z ^ l = moebiusCoordinate al be y →
      Chain l a z (ovr l al be S)

def chF (l : ℕ) {n : ℕ} (a : Fin n → Option k) : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k)) :=
  IntermediateField.adjoin (RatFunc k) {z | ∃ S, Chain l a z S}

end MoebiusChainField

open MoebiusChainField SpecialisationDatum SpecialisationGaussData GenusZeroSpecialisation HR

def TowerLeChainField : Prop :=
  ∀ (k : Type) [Field k] (p l n : ℕ) (a : Fin n → Option k), IsAlgClosed k → p.Prime →
    CharP k p → (∀ x : k, ∃ m : ℕ, 1 ≤ m ∧ x ^ (p ^ m) = x) → l.Prime → p ≠ l → 3 ≤ n →
    Function.Injective a → ((MarkedLineTower l a : IntermediateField _ _) ≤ chF l a)

def ChainsMemTower : Prop :=
  ∀ (k : Type) [Field k] (l n : ℕ) (a : Fin n → Option k), IsAlgClosed k → l.Prime →
    (l : k) ≠ 0 → Function.Injective a → ∀ z S, Chain l a z S → z ∈ (MarkedLineTower l a : IntermediateField _ _)

def ClosureResidueFieldIsAlgClosed : Prop :=
  ∀ (K : Type) [Field K] (u : ValuationSubring (HE.Cl K)), IsAlgClosed (ClosureResidueField u)

def RatFuncMemResidueRange : Prop :=
  ∀ (K : Type) [Field K] (l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K))
    (P : Pre l a u) (q : RatFunc (ClosureResidueField u)), ∃ m, P.j m = algebraMap _ _ q

def ReducedChainMemResidueRange : Prop :=
  ∀ (K : Type) [Field K] (p l n : ℕ) (a : Fin n → Option (HE.Cl K)) (u : ValuationSubring (HE.Cl K)),
    l.Prime → 3 ≤ n → PtNorm a → Good p l u a → ∀ P : Pre l a u,
      ∀ zb Sb, Chain l (abar u a) zb Sb → ∃ m, P.j m = zb

def MoebiusChainField.rj {K : Type} [Field K] {l n : ℕ} {a : Fin n → Option (HE.Cl K)}
    {u : ValuationSubring (HE.Cl K)} (P : Pre l a u) (hS : ∀ q : RatFunc (ClosureResidueField u), ∃ m, P.j m = algebraMap _ _ q) :
    IntermediateField (RatFunc (ClosureResidueField u)) (AlgebraicClosure (RatFunc (ClosureResidueField u))) :=
  { P.j.fieldRange with
    algebraMap_mem' := fun q => by
      obtain ⟨m, hm⟩ := hS q
      exact ⟨m, hm⟩ }

theorem reducedTowerLeResidueRange_of (hA : TowerLeChainField) (hC : ClosureResidueFieldIsAlgClosed) (hS : RatFuncMemResidueRange) (hL : ReducedChainMemResidueRange) :
    ReducedTowerLeResidueRange := by
  intro K _ p l n a u hl hn ha hu P y
  obtain ⟨hu0, hp, hpl, hch, hfin, hinj⟩ := hu
  have hAI := hA (ClosureResidueField u) p l n (abar u a) (hC K u) hp hch hfin hl hpl hn hinj
  have hle : chF l (abar u a) ≤ MoebiusChainField.rj P (hS K l n a u P) := by
    unfold chF
    rw [IntermediateField.adjoin_le_iff]
    rintro z ⟨S, hz⟩
    obtain ⟨m, hm⟩ := hL K p l n a u hl hn ha ⟨hu0, hp, hpl, hch, hfin, hinj⟩ P z S hz
    exact ⟨m, hm⟩
  have hy := hle (hAI y.2)
  obtain ⟨m, hm⟩ := hy
  exact ⟨m, hm⟩

end G
end PadicSections
