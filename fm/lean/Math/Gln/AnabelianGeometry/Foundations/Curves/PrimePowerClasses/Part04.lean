import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrimePowerClasses.Statement
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
theorem representativesLeFlows_of_graphFlow (hFL : GraphFlowStatement) (hM2 : M2) (hM3 : M3) (hM4 : M4) : RepresentativesLeFlows := by
  intro l _ Ω κ F _ _ _ _ b M p hp hfin S hS
  have : Fact p.Prime := ⟨hp⟩
  have hEq : Equivalence M.SameChartValues := (hM2 l Ω κ F b M).1
  have : Finite (BadPlace M) := (hM3 l Ω κ F b M).1.to_subtype
  have : Finite (BadPlaceClasses M) := by unfold BadPlaceClasses; exact (Set.finite_range _).to_subtype
  letI : Fintype (BadPlace M) := Fintype.ofFinite _
  letI : Fintype (BadPlaceClasses M) := Fintype.ofFinite _
  have hbad : ∀ w w', M.SameChartValues w w' → ¬ M.Gd w → ¬ M.Gd w' := by
    intro w w' h hw hw' ; exact hw ((hw'.1 w (hEq.symm h)).symm ▸ hw')
  have hgood : ∀ w w', M.SameChartValues w w' → M.Gd w → w' = w := fun w w' h hw => hw.1 w' h
  let ez : (BadPlace M → ZMod p) → M.SpecialFibrePlace → ZMod p := fun s w => if h : M.Gd w then 0 else s ⟨w, h⟩
  have hext : ∀ s (X : Set M.SpecialFibrePlace), ∑ᶠ w ∈ X, ez s w = ∑ e with e.1 ∈ X, s e := by
    intro s X
    rw [finsum_mem_def, finsum_eq_sum_of_support_subset (s := (Finset.univ : Finset (BadPlace M)).map ⟨Subtype.val, Subtype.val_injective⟩)]
    · rw [Finset.sum_map, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [Function.Embedding.coeFn_mk, Set.indicator_apply, ez, dif_neg e.2]
    · intro w hw
      by_cases hg : M.Gd w
      · exact absurd (by simp [Set.indicator_apply, ez, hg]) hw
      · simp only [Finset.coe_map, Finset.coe_univ, Set.image_univ, Function.Embedding.coeFn_mk, Set.mem_range]
        exact ⟨⟨w, hg⟩, rfl⟩
  have hflow : ∀ s : BadPlace M → ZMod p, (∀ v : Fin M.n, ∑ e with e.1.1 = v, s e = 0) →
      (∀ v : BadPlaceClasses M, ∑ e with BadPlaceClass M e = v, s e = 0) → M.IsFlow₂ (ez s) := by
    intro s h1 h2
    refine ⟨fun w hw => by simp [ez, hw], fun w => ?_, fun i => ?_⟩
    · rw [hext]
      by_cases hw : M.Gd w
      · refine Finset.sum_eq_zero fun e he => absurd ?_ e.2
        have := hgood w e.1 (Finset.mem_filter.1 he).2 hw
        rw [this]; exact hw
      · rw [← h2 (BadPlaceClass M ⟨w, hw⟩)]
        refine Finset.sum_congr (Finset.filter_congr fun e _ => ?_) fun _ _ => rfl
        simp only [Set.mem_ofPred_eq, BadPlaceClass]
        constructor
        · intro h; apply Subtype.ext; apply Set.ext; intro x
          exact ⟨fun hx => hEq.trans h hx, fun hx => hEq.trans (hEq.symm h) hx⟩
        · intro h
          have hm : e.1 ∈ {w' | M.SameChartValues e.1 w'} := hEq.refl e.1
          have h' : {w' | M.SameChartValues e.1 w'} = {w' | M.SameChartValues w w'} := congrArg Subtype.val h
          rw [h'] at hm; exact hm
    · rw [← finsum_mem_range (f := ez s) (sigma_mk_injective (i := i)), hext, ← h1 i]
      refine Finset.sum_congr (Finset.filter_congr fun e _ => ?_) fun _ _ => rfl
      constructor
      · rintro ⟨W, hW⟩; rw [← hW]
      · intro h
        obtain ⟨⟨j, W⟩, he⟩ := e
        simp only at h; subst h; exact ⟨W, rfl⟩
  by_cases hne : Nonempty (BadPlace M)
  · obtain ⟨e0⟩ := hne
    have hconn : ∀ (S₁ : Set (Fin M.n)) (S₂ : Set (BadPlaceClasses M)), (∀ e, (fun e : BadPlace M => e.1.1) e ∈ S₁ ↔ BadPlaceClass M e ∈ S₂) →
        (S₁ = ∅ ∧ S₂ = ∅) ∨ (S₁ = Set.univ ∧ S₂ = Set.univ) := by
      intro S₁ S₂ hS12
      have hcl : ∀ w w' : M.SpecialFibrePlace, M.SameChartValues w w' → w.1 ∈ S₁ → w'.1 ∈ S₁ := by
        intro w w' h h1
        by_cases hw : M.Gd w
        · rw [hgood w w' h hw]; exact h1
        · have hw' := hbad w w' h hw
          have hc : BadPlaceClass M ⟨w, hw⟩ = BadPlaceClass M ⟨w', hw'⟩ := by
            apply Subtype.ext; apply Set.ext; intro x
            exact ⟨fun hx => hEq.trans (hEq.symm h) hx, fun hx => hEq.trans h hx⟩
          have h3 := (hS12 ⟨w, hw⟩).1 h1
          rw [hc] at h3
          exact (hS12 ⟨w', hw'⟩).2 h3
      have hv : ∀ v : BadPlaceClasses M, ∃ e, BadPlaceClass M e = v := fun v => by
        obtain ⟨e, he⟩ := v.2; exact ⟨e, Subtype.ext he⟩
      rcases hM4 l Ω κ F b M S₁ hcl with h | h
      · left; refine ⟨h, Set.eq_empty_iff_forall_notMem.2 fun v hv2 => ?_⟩
        obtain ⟨e, rfl⟩ := hv v
        have h3 := (hS12 e).2 hv2; rw [h] at h3; exact h3
      · right; refine ⟨h, Set.eq_univ_iff_forall.2 fun v => ?_⟩
        obtain ⟨e, rfl⟩ := hv v
        exact (hS12 e).1 (h ▸ Set.mem_univ _)
    obtain ⟨t, -, hcardFL, hidx⟩ := (hFL p (BadPlace M) (Fin M.n) (BadPlaceClasses M) (fun e => e.1.1) (BadPlaceClass M)).1 hconn ⟨BadPlaceClass M e0⟩
    have hQ : Nat.card ((BadPlace M → ZMod p) ⧸ ComponentClassSpan M p) = p ^ t := hidx
    have : Finite ((BadPlace M → ZMod p) ⧸ ComponentClassSpan M p) := Nat.finite_of_card_ne_zero (by rw [hQ]; exact (pow_pos hp.pos t).ne')
    letI := Fintype.ofFinite ((BadPlace M → ZMod p) ⧸ ComponentClassSpan M p)
    have h1 : S.card ≤ p ^ t := by
      rw [← hQ, Nat.card_eq_fintype_card]
      have hc : S.card = (S.image (QuotientAddGroup.mk : _ → (BadPlace M → ZMod p) ⧸ ComponentClassSpan M p)).card := by
        refine (Finset.card_image_of_injOn fun s hs s' hs' h => ?_).symm
        have h' := neg_mem (QuotientAddGroup.eq.1 h)
        rw [neg_add_rev, neg_neg, ← sub_eq_neg_add] at h'
        exact hS s hs s' hs' h'
      rw [hc]; exact Finset.card_le_univ _
    have h2 : p ^ t ≤ Nat.card {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s} := by
      rw [← hcardFL]
      refine Nat.card_le_card_of_injective (fun s => ⟨ez s.1, hflow s.1 (by convert s.2.1) (by convert s.2.2)⟩) fun s s' h => ?_
      apply Subtype.ext; funext e
      have h3 := congrFun (congrArg (fun z : {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s} => z.1) h) e.1
      simpa [ez, e.2] using h3
    exact h1.trans h2
  · have : IsEmpty (BadPlace M) := not_nonempty_iff.1 hne
    have hS1 : S.card ≤ 1 := Finset.card_le_one.2 fun s _ s' _ => funext fun e => isEmptyElim e
    have : Nonempty {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s} := ⟨⟨0, fun _ _ => rfl, fun _ => by simp, fun _ => by simp⟩⟩
    exact hS1.trans Nat.card_pos
end PadicSections.G.LocalCurveModels
