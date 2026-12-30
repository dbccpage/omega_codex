import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FiniteClasses.Family

noncomputable section

namespace PadicSections
namespace G
namespace NewPointExtension

open B FrattiniFrame LabelledGroupData FamilyLimitIsomorphism GeneralFamilyTypeFiniteness UltralimitFunctionField

def New {F : Fam} (o : MarkedFamilyMember F) (x : HPlace F.k (F.L o.i)) : Prop :=
  (∀ a, x ≠ o.P a) ∧ ∀ c, x ≠ F.S o.i c

def snocObject {F : Fam} (o : MarkedFamilyMember F) (x : HPlace F.k (F.L o.i)) (hx : New o x) : MarkedFamilyMember F where
  i := o.i
  s := o.s + 1
  P := Fin.snoc (α := fun _ => HPlace F.k (F.L o.i)) o.P x
  inj := by
    intro a c h
    refine Fin.lastCases (motive := fun a => _ = Fin.snoc (α := fun _ => HPlace F.k (F.L o.i)) o.P x c → a = c) ?_ ?_ a h
    · refine Fin.lastCases (motive := fun c => Fin.snoc (α := fun _ => HPlace F.k (F.L o.i)) o.P x (Fin.last _) = Fin.snoc (α := fun _ => HPlace F.k (F.L o.i)) o.P x c → Fin.last _ = c) ?_ ?_ c
      · intro _; rfl
      · intro c h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h; exact absurd h (hx.1 c)
    · intro a
      refine Fin.lastCases (motive := fun c => Fin.snoc (α := fun _ => HPlace F.k (F.L o.i)) o.P x a.castSucc = Fin.snoc (α := fun _ => HPlace F.k (F.L o.i)) o.P x c → a.castSucc = c) ?_ ?_ c
      · intro h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h; exact absurd h.symm (hx.1 a)
      · intro c h; simp only [Fin.snoc_castSucc] at h; rw [o.inj h]
  off := by
    intro a c
    refine Fin.lastCases (motive := fun a => Fin.snoc (α := fun _ => HPlace F.k (F.L o.i)) o.P x a ≠ F.S o.i c) ?_ ?_ a
    · simp only [Fin.snoc_last]; exact hx.2 c
    · intro a; simp only [Fin.snoc_castSucc]; exact o.off a c

def UltralimitUncountable : Prop :=
  ∀ (F : Fam), PrimeCharFamilyHypotheses F → ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite →
    ∀ (ix : ℕ → F.I) (D : GeneralUltralimitData F U ix) (X : ∀ i, Set (HPlace F.k (F.L (ix i)))),
      (∀ i, ((i + 1 : ℕ) : ℕ∞) ≤ (X i).encard) →
      ¬ (D.pl '' {x | ∀ i, x i ∈ X i}).Countable

def NewPointsIsomorphicLimits : Prop :=
  ∀ (F : Fam), PrimeCharFamilyHypotheses F → ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite →
    ∀ (n : ℕ) (o : ℕ → MarkedFamilyMember F), (∀ i, (o i).s = n) → ∀ D : GeneralUltralimitData F U (fun i => (o i).i),
    ∃ C : Set (HPlace (UP U (kS F)) D.Sf), C.Countable ∧
      ∀ (x y : ∀ i, HPlace F.k (F.L (o i).i)) (hx : ∀ i, New (o i) (x i)) (hy : ∀ i, New (o i) (y i)),
        D.pl x ∉ C → D.pl y ∉ C →
        GeneralUltralimitsIsomorphic F U (fun i => snocObject (o i) (x i) (hx i)) (fun i => snocObject (o i) (y i) (hy i))

end NewPointExtension
end G
end PadicSections
