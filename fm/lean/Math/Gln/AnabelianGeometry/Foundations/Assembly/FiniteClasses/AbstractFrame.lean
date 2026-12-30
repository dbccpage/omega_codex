import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.BackAndForth.GradedEquivalence
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import Gln.AnabelianGeometry.Foundations.Combinatorics.BackAndForth.FiniteOrCofiniteBound

namespace PadicSections
namespace G
namespace FrameLevelRelation

open GradedDefinability LabelledGroupData

structure Frame where
  O : Type
  sz : O → ℕ
  Ext : O → O → Prop
  Q : Type
  [grpQ : Group Q]
  dat : ℕ → O → Dat Q
  IsoL : (ℕ → O) → (ℕ → O) → Prop
  U : Ultrafilter ℕ
  m : ℕ

attribute [instance] Frame.grpQ

variable (F : Frame)

def rel (r j : ℕ) : F.O → F.O → Prop := Lev F.Ext (fun o o' => Same (F.dat j o) (F.dat j o')) r

structure Leaves : Prop where
  cof : (F.U : Filter ℕ) ≤ Filter.cofinite
  extSz : ∀ o x, F.Ext o x → F.sz x = F.sz o + 1
  same : ∀ j, Equivalence fun o o' => Same (F.dat j o) (F.dat j o')
  fin0 : ∀ j s, FinClOn (fun o => F.sz o = s) fun o o' => Same (F.dat j o) (F.dat j o')
  lim : ∀ r j n (s t : ℕ → F.O), (∀ i, F.sz (s i) = n) → (∀ i, F.sz (t i) = n) → F.IsoL s t →
    ∀ᶠ i in (F.U : Filter ℕ), rel F r j (s i) (t i)
  big : ∀ n, LargeExtensionBound.BigOn F.IsoL F.sz F.Ext n
  bf : ∀ n (s t : ℕ → F.O), (∀ i, F.sz (s i) = n) → (∀ i, F.sz (t i) = n) →
    (∀ i, rel F i (F.m + i) (s i) (t i)) → F.IsoL s t

theorem block (h : Leaves F) :
    (∀ r j, Equivalence (rel F r j)) ∧
    (∀ r j s, FinClOn (fun o => F.sz o = s) (rel F r j)) ∧
    (∀ r j n (c : F.O), DefinableOnSize F.U F.IsoL F.sz n {o | rel F r j c o}) ∧
    (∀ r j n (c : F.O), ∃ B : ℕ, ∀ o, F.sz o = n →
      {x | F.Ext o x ∧ rel F r j c x}.encard ≤ B ∨ {x | F.Ext o x ∧ ¬ rel F r j c x}.encard ≤ B) ∧
    (∀ n (A : Set F.O), DefinableOnSize F.U F.IsoL F.sz n A →
      ∃ r, ∀ o o', F.sz o = n → F.sz o' = n → rel F r (F.m + r) o o' → (o ∈ A ↔ o' ∈ A)) := by
  have heq : ∀ r j, Equivalence (rel F r j) := fun r j => lev_equiv _ _ (h.same j) r
  have hdef : ∀ r j n (c : F.O), DefinableOnSize F.U F.IsoL F.sz n {o | rel F r j c o} :=
    fun r j n c => definableOnSize_class F.U F.IsoL F.sz n _ (heq r j) (h.lim r j n) c
  exact ⟨heq, fun r j => finClOn_lev F.sz F.Ext _ h.extSz (h.fin0 j) r, hdef,
    fun r j n c => LargeExtensionBound.bound_of_big F.U F.IsoL F.sz F.Ext n h.extSz _ (hdef r j (n + 1) c) (h.big n),
    fun n A hA => exists_level_mem_iff_of_definableOnSize F.U F.IsoL F.sz n (fun i => rel F i (F.m + i)) A (h.bf n) hA⟩

end FrameLevelRelation
end G
end PadicSections
