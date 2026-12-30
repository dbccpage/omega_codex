import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.MatchingDefs
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera

noncomputable section
open Pointwise
namespace PadicSections
namespace G
open B HR GenusOneLevelSubgroup MultiplicityOne₂ Fin1

theorem keeps_cusps_of_towerFrobenius_of_fixed {l n : ℕ} {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (lab : Fin n → HPlace k L) (Q : ℕ) (ph : twT k L A l (Set.range lab) ≃+* twT k L A l (Set.range lab))
    (hF : twFrob Q ph) (hfix : ∀ i, CurveTraceFormula.phFix ph (lab i)) : KeepsS l lab ph := by
  intro i W
  simp only [twOverSet, Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro h
    ext a
    obtain ⟨b, hb⟩ := hF.2.1 a
    have h1 : a ∈ (W.comap ph.toRingHom).comap (algebraMap L (twT k L A l (Set.range lab))) ↔
        algebraMap L (twT k L A l (Set.range lab)) b ∈ W := by
      show ph (algebraMap L _ a) ∈ W ↔ _
      rw [hb]
    rw [h1, hfix i a b hb, ← h]
    rfl
  · intro h
    ext b
    obtain ⟨a, ha⟩ := hF.2.2.1 b
    have hab : ph (algebraMap L (twT k L A l (Set.range lab)) a) = algebraMap L _ b := by
      rw [← ha]; simp
    have h1 : a ∈ (W.comap ph.toRingHom).comap (algebraMap L (twT k L A l (Set.range lab))) ↔
        algebraMap L (twT k L A l (Set.range lab)) b ∈ W := by
      show ph (algebraMap L _ a) ∈ W ↔ _
      rw [hab]
    rw [h] at h1
    show algebraMap L _ b ∈ W ↔ _
    rw [← h1]
    exact hfix i a b hab

theorem genusOneWitness_curve_marking_keeps_rel {l n : ℕ} {G E : Type} [Group G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {π : E →* G} {c : Fin n → π.ker} {C : Cv l} {lab : Fin n → HPlace C.k C.L} {Q : ℕ}
    {al : towerGaloisGroup₂ C.k C.L C.A l (Set.range lab) ≃ₜ* π.ker}
    {ph : twT C.k C.L C.A l (Set.range lab) ≃+* twT C.k C.L C.A l (Set.range lab)} {e : E}
    (h : W1 π c C lab Q al ph e) :
    IsHyperbolicCurveData C.k C.L C.A 1 lab ∧ IsInertiaMarking π.ker c l lab al ∧ KeepsS l lab ph ∧ MarkingIntertwinesConj π.ker l lab ph al e := by
  obtain ⟨hg, hinj, -, hhyp, hfrob, hfix, hmark, hrel⟩ := h
  refine ⟨⟨C.hyp.2.2.2.2.1, by exact_mod_cast hg, hinj, hhyp, C.hyp.2.2.2.2.2.1, C.hyp.2.2.2.2.2.2⟩,
    fun i => ?_, keeps_cusps_of_towerFrobenius_of_fixed lab Q ph hfrob hfix, hrel⟩
  obtain ⟨W, hW, f, hf⟩ := hmark i
  exact ⟨W, ⟨lab i, Set.mem_singleton _, hW⟩, f, hf⟩

end G
end PadicSections
