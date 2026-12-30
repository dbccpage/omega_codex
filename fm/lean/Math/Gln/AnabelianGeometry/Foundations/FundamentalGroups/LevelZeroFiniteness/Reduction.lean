import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroFiniteness.FiniteDataCode
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroFiniteness.Statement
import Gln.AnabelianGeometry.Foundations.Assembly.FiniteClasses.RationalFamily

noncomputable section

namespace PadicSections
namespace G
namespace FiniteClassesLevelZero

open FrattiniFrame LabelledGroupData GradedDefinability FiniteClassesByCode LevelZeroFiniteness

lemma labAt_none {k L : Type} [Field k] [Field L] [Algebra k L] {n s : ℕ}
    (S : Fin n → B.HPlace k L) (P : Fin s → B.HPlace k L) (i : ℕ) (hi : n + s ≤ i) :
    labAt S P i = none := by
  unfold labAt
  rw [dif_neg (by omega), dif_neg (by omega)]

lemma stab_empty (F : Fam) (j : ℕ) (o : MarkedFamilyMember F) (i : ℕ) (hi : F.n + o.s ≤ i) :
    (objectDatum F j o).stab i = ∅ := by
  ext H
  simp only [objectDatum, dat]
  refine ⟨?_, fun h => h.elim⟩
  rintro ⟨V, hV, -⟩
  rw [labAt_none _ _ i hi] at hV
  cases hV

lemma can_empty (F : Fam) (j : ℕ) (o : MarkedFamilyMember F) (i : ℕ) (hi : F.n + o.s ≤ i) :
    (objectDatum F j o).can i = ∅ := by
  ext x
  simp only [objectDatum, dat]
  refine ⟨?_, fun h => h.elim⟩
  rintro ⟨V, hV, -⟩
  rw [labAt_none _ _ i hi] at hV
  cases hV

theorem fin0_of (hL : Fin0Leaf) : ∀ F : Fam, FamHyp F ∧ F.p.Prime → ∀ j s : ℕ,
    FinClOn (fun o : MarkedFamilyMember F => o.s = s) fun o o' => Same (objectDatum F j o) (objectDatum F j o') := by
  intro F hF j s
  obtain ⟨hQ, hb⟩ := hL F hF
  by_cases hne : ∃ o : MarkedFamilyMember F, o.s = s
  · obtain ⟨o0, -⟩ := hne
    have := hQ ⟨o0.i⟩
    obtain ⟨N, R, hNR⟩ := hb j s
    exact finCl (F.n + s) R N (objectDatum F j) _ (fun o ho => (hNR o ho).1)
      (fun o ho => (hNR o ho).2.1) (fun o ho => (hNR o ho).2.2)
      (fun o ho i hi => stab_empty F j o i (ho ▸ hi)) (fun o ho i hi => can_empty F j o i (ho ▸ hi))
  · exact ⟨Unit, inferInstance, fun _ => (), fun o _ ho _ => absurd ⟨o, ho⟩ hne⟩

theorem fin0_top (hL : Fin0Leaf) : FamilyTypeFiniteness.FiniteClassesAtLevelZero :=
  fun F hF => fin0_of hL F ⟨hF.1, hF.2.1⟩

end FiniteClassesLevelZero
end G
end PadicSections
