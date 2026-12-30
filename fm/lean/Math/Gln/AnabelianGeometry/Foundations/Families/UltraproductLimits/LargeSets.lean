import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.LargeSetStatements
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.Statements

noncomputable section

namespace PadicSections
namespace G
namespace LargeExtensionCount

open B FrattiniFrame LabelledGroupData FamilyLimitIsomorphism GeneralFamilyTypeFiniteness NewPointExtension LimitIsomorphismProperties UltralimitFunctionField

theorem ext_eq_snoc {F : Fam} (o x : MarkedFamilyMember F) (h : Ext F o x) :
    ∃ (p : HPlace F.k (F.L o.i)) (hp : New o p), snocObject o p hp = x := by
  obtain ⟨i0, s0, P0, inj0, off0⟩ := o
  obtain ⟨i1, s1, P1, inj1, off1⟩ := x
  obtain ⟨hi, hs, hP⟩ := h
  simp only at hi hs hP
  subst hi hs
  simp only [Fin.cast_eq_self] at hP
  refine ⟨P1 (Fin.last _), ⟨fun a e => ?_, fun c => off1 _ c⟩, ?_⟩
  · have := inj1 (e.trans (hP a).symm)
    exact (Fin.castSucc_lt_last a).ne' this
  · have e : (Fin.snoc (α := fun _ => HPlace F.k (F.L i1)) P0 (P1 (Fin.last _)) : Fin (s0 + 1) → _) = P1 := by
      funext a
      refine Fin.lastCases ?_ (fun a => ?_) a
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc]; exact (hP a).symm
    simp only [snocObject]
    congr

theorem card_last {F : Fam} (o : MarkedFamilyMember F) (i : ℕ) (Z : Set (MarkedFamilyMember F)) (hZ : Z ⊆ {x | Ext F o x})
    (hc : ((i + 1 : ℕ) : ℕ∞) ≤ Z.encard) :
    ((i + 1 : ℕ) : ℕ∞) ≤ ({p | ∃ hp : New o p, snocObject o p hp ∈ Z}).encard := by
  have hne : Z.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h] at hc
  obtain ⟨x0, hx0⟩ := hne
  have : Nonempty (HPlace F.k (F.L o.i)) := ⟨(ext_eq_snoc o x0 (hZ hx0)).choose⟩
  have cong : ∀ p q (hp : New o p) (hq : New o q), p = q → snocObject o p hp = snocObject o q hq := by
    rintro p _ hp hq rfl; rfl
  refine hc.trans (Set.encard_le_encard_of_injOn
    (f := fun x => Classical.epsilon (fun p => ∃ hp : New o p, snocObject o p hp = x)) ?_ ?_)
  · intro x hx
    obtain ⟨hp, e⟩ := Classical.epsilon_spec (ext_eq_snoc o x (hZ hx))
    exact ⟨hp, (congrArg (· ∈ Z) e).mpr hx⟩
  · intro x hx y hy hxy
    obtain ⟨hp, e⟩ := Classical.epsilon_spec (ext_eq_snoc o x (hZ hx))
    obtain ⟨hq, e'⟩ := Classical.epsilon_spec (ext_eq_snoc o y (hZ hy))
    exact e.symm.trans ((cong _ _ hp hq hxy).trans e')

theorem big_of (hU : UltralimitUncountable) (hC : NewPointsIsomorphicLimits) (hL : LimitDataExist) : LargeSetsProperty := by
  intro F hF U hUc n o hon X Y hXY
  obtain ⟨D⟩ := hL F hF U hUc (fun i => (o i).i)
  obtain ⟨C, hCc, hCiso⟩ := hC F hF U hUc n o hon D
  have ex : ∀ Z : ℕ → Set (MarkedFamilyMember F), (∀ i, Z i ⊆ {x | Ext F (o i) x}) →
      (∀ i, ((i + 1 : ℕ) : ℕ∞) ≤ (Z i).encard) →
      ∃ x : ∀ i, HPlace F.k (F.L (o i).i),
        (∀ i, ∃ hp : New (o i) (x i), snocObject (o i) (x i) hp ∈ Z i) ∧ D.pl x ∉ C := by
    intro Z hZ hc
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    apply hU F hF U hUc (fun i => (o i).i) D
      (fun i => {p | ∃ hp : New (o i) p, snocObject (o i) p hp ∈ Z i})
      (fun i => card_last (o i) i (Z i) (hZ i) (hc i))
    exact hCc.mono (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
  obtain ⟨x, hx, hxC⟩ := ex X (fun i => (hXY i).1) (fun i => (hXY i).2.2.1)
  obtain ⟨y, hy, hyC⟩ := ex Y (fun i => (hXY i).2.1) (fun i => (hXY i).2.2.2)
  choose hxn hxX using hx
  choose hyn hyY using hy
  exact ⟨fun i => snocObject (o i) (x i) (hxn i), fun i => snocObject (o i) (y i) (hyn i),
    fun i => ⟨hxX i, hyY i⟩, hCiso x y hxn hyn hxC hyC⟩

end LargeExtensionCount
end G
end PadicSections
