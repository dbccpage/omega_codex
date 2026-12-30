import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardReduction.DegreeOfReduction
import Gln.AnabelianGeometry.Foundations.Combinatorics.BipartiteGraphFlows.Main
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.X
open PadicSections.B PadicSections.G.LocalCurveModels

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
variable {A : Type} [AddCommGroup A]

theorem finsum_mem_eq_sum_badPlaces (hfin : {w : M.SpecialFibrePlace | ¬ M.Gd w}.Finite) (s : M.SpecialFibrePlace → A) (hs : ∀ w, M.Gd w → s w = 0)
    (P : M.SpecialFibrePlace → Prop) : ∑ᶠ w ∈ {w | P w}, s w = ∑ w ∈ hfin.toFinset, if P w then s w else 0 := by
  rw [finsum_mem_def, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?_]
  · apply Finset.sum_congr rfl
    intro w _
    simp [Set.indicator_apply]
  · intro w hw
    rw [Function.mem_support] at hw
    rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    intro hg
    apply hw
    simp [Set.indicator_apply, hs w hg]

theorem finsum_component_eq_sum_badPlaces (hfin : {w : M.SpecialFibrePlace | ¬ M.Gd w}.Finite) (s : M.SpecialFibrePlace → A) (hs : ∀ w, M.Gd w → s w = 0)
    (i : Fin M.n) : ∑ᶠ W, s ⟨i, W⟩ = ∑ w ∈ hfin.toFinset, if w.1 = i then s w else 0 := by
  let f : HPlace κ (M.Fb i) → M.SpecialFibrePlace := fun W => ⟨i, W⟩
  have hinj : Set.InjOn f (f ⁻¹' ↑hfin.toFinset) :=
    fun x _ y _ h => eq_of_heq (Sigma.mk.inj_iff.1 h).2
  rw [finsum_eq_sum_of_support_subset (fun W => s ⟨i, W⟩) (s := hfin.toFinset.preimage f hinj) ?_]
  · rw [← Finset.sum_preimage f hfin.toFinset hinj (fun w => if w.1 = i then s w else 0)]
    · apply Finset.sum_congr rfl
      intro W _
      exact (if_pos rfl).symm
    · intro w _ hw
      rw [if_neg]
      intro h
      apply hw
      subst h
      exact ⟨w.2, rfl⟩
  · intro W hW
    rw [Function.mem_support] at hW
    rw [Finset.coe_preimage, Set.mem_preimage, Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    intro hg
    exact hW (hs _ hg)

def BadPlaceSetoid (hfin : {w : M.SpecialFibrePlace | ¬ M.Gd w}.Finite) (hSm : Equivalence M.SameChartValues) : Setoid {x // x ∈ hfin.toFinset} :=
  ⟨fun e e' => M.SameChartValues e.1 e'.1, ⟨fun e => hSm.refl _, fun h => hSm.symm h, fun h h' => hSm.trans h h'⟩⟩

theorem mem_badPlaces_toFinset_iff (hfin : {w : M.SpecialFibrePlace | ¬ M.Gd w}.Finite) (w : M.SpecialFibrePlace) : w ∈ hfin.toFinset ↔ ¬ M.Gd w := by
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

theorem flow_iff_sum_badPlaces_eq_zero (hfin : {w : M.SpecialFibrePlace | ¬ M.Gd w}.Finite) (hSm : Equivalence M.SameChartValues) (s : M.SpecialFibrePlace → A)
    (hs : ∀ w, M.Gd w → s w = 0) :
    M.IsFlow₂ s ↔ (∀ v : Fin M.n, ∑ e : {x // x ∈ hfin.toFinset} with e.1.1 = v, s e.1 = 0) ∧
      ∀ v' : Quotient (BadPlaceSetoid M hfin hSm),
        ∑ e : {x // x ∈ hfin.toFinset} with Quotient.mk (BadPlaceSetoid M hfin hSm) e = v', s e.1 = 0 := by
  have hpart : ∀ v : Fin M.n, ∑ᶠ W, s ⟨v, W⟩ = ∑ e : {x // x ∈ hfin.toFinset} with e.1.1 = v, s e.1 := by
    intro v
    rw [finsum_component_eq_sum_badPlaces M hfin s hs v, Finset.sum_filter, ← Finset.sum_coe_sort hfin.toFinset]
  have hcl : ∀ w, ∑ᶠ w' ∈ {w' | M.SameChartValues w w'}, s w' =
      ∑ e : {x // x ∈ hfin.toFinset}, if M.SameChartValues w e.1 then s e.1 else 0 := by
    intro w
    rw [finsum_mem_eq_sum_badPlaces M hfin s hs, ← Finset.sum_coe_sort hfin.toFinset]
  have hcls : ∀ e0 : {x // x ∈ hfin.toFinset}, (∑ e : {x // x ∈ hfin.toFinset}, if M.SameChartValues e0.1 e.1 then s e.1 else 0) =
      ∑ e : {x // x ∈ hfin.toFinset} with Quotient.mk (BadPlaceSetoid M hfin hSm) e =
        Quotient.mk (BadPlaceSetoid M hfin hSm) e0, s e.1 := by
    intro e0
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    apply if_congr _ rfl rfl
    rw [Quotient.eq]
    exact ⟨fun h => hSm.symm h, fun h => hSm.symm h⟩
  constructor
  · rintro ⟨-, h2, h3⟩
    refine ⟨fun v => (hpart v) ▸ h3 v, fun v' => ?_⟩
    induction v' using Quotient.inductionOn with
    | h e0 => rw [← hcls e0, ← hcl e0.1]; exact h2 e0.1
  · rintro ⟨h1, h2⟩
    refine ⟨hs, fun w => ?_, fun i => (hpart i).trans (h1 i)⟩
    by_cases hg : M.Gd w
    · rw [hcl]
      apply Finset.sum_eq_zero
      intro e _
      rw [if_neg]
      intro h
      have := hg.1 _ h
      exact (mem_badPlaces_toFinset_iff M hfin e.1).1 e.2 (this ▸ hg)
    · rw [hcl w, hcls ⟨w, (mem_badPlaces_toFinset_iff M hfin w).2 hg⟩]
      exact h2 _

end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem flow_rank_add_card_eq_card_badPlaces_add_one (hfin : {w : M.SpecialFibrePlace | ¬ M.Gd w}.Finite) (hSm : Equivalence M.SameChartValues)
    (h4M : ∀ S : Set (Fin M.n), (∀ w w', M.SameChartValues w w' → w.1 ∈ S → w'.1 ∈ S) → S = ∅ ∨ S = Set.univ)
    (hn : 0 < M.n) (p : ℕ) [hp : Fact p.Prime] (t : ℕ) (hcard : Nat.card {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s} = p ^ t) :
    t + M.n + Nat.card (Quotient (BadPlaceSetoid M hfin hSm)) = Fintype.card {x // x ∈ hfin.toFinset} + 1 := by
  set E := {x // x ∈ hfin.toFinset}
  set st := BadPlaceSetoid M hfin hSm
  have hgood : ∀ w : M.SpecialFibrePlace, M.Gd w → ∀ w', M.SameChartValues w w' → w' = w := fun w hw w' h => hw.1 w' h
  have eqv : {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s} ≃ {s : E → ZMod p // (∀ v : Fin M.n, ∑ e with e.1.1 = v, s e = 0) ∧
      ∀ v' : Quotient st, ∑ e with Quotient.mk st e = v', s e = 0} :=
    { toFun := fun s => ⟨fun e => s.1 e.1, (flow_iff_sum_badPlaces_eq_zero M hfin hSm s.1 s.2.1).1 s.2⟩
      invFun := fun s => ⟨fun w => if h : w ∈ hfin.toFinset then s.1 ⟨w, h⟩ else 0, by
        have hs0 : ∀ w, M.Gd w → (fun w => if h : w ∈ hfin.toFinset then s.1 ⟨w, h⟩ else 0) w = 0 := by
          intro w hw
          simp only
          rw [dif_neg]
          exact fun h => (mem_badPlaces_toFinset_iff M hfin w).1 h hw
        refine (flow_iff_sum_badPlaces_eq_zero M hfin hSm _ hs0).2 ?_
        simp only [Finset.coe_mem, dif_pos]
        exact s.2⟩
      left_inv := by
        intro s
        apply Subtype.ext
        funext w
        simp only
        split_ifs with h
        · rfl
        · exact (s.2.1 w (by rwa [mem_badPlaces_toFinset_iff, not_not] at h)).symm
      right_inv := by
        intro s
        apply Subtype.ext
        funext e
        simp }
  by_cases hE : Nonempty E
  · have hconn : ∀ (S : Set (Fin M.n)) (S' : Set (Quotient st)),
        (∀ e : E, e.1.1 ∈ S ↔ Quotient.mk st e ∈ S') → (S = ∅ ∧ S' = ∅) ∨ (S = Set.univ ∧ S' = Set.univ) := by
      intro S S' hSS
      have hcl : ∀ w w', M.SameChartValues w w' → w.1 ∈ S → w'.1 ∈ S := by
        intro w w' h hw
        by_cases hg : M.Gd w
        · rwa [hgood w hg w' h]
        · by_cases hg' : M.Gd w'
          · rwa [← hgood w' hg' w (hSm.symm h)]
          · have e1 := (hSS ⟨w, (mem_badPlaces_toFinset_iff M hfin w).2 hg⟩).1 hw
            have e2 : Quotient.mk st ⟨w, (mem_badPlaces_toFinset_iff M hfin w).2 hg⟩ =
                Quotient.mk st ⟨w', (mem_badPlaces_toFinset_iff M hfin w').2 hg'⟩ := Quotient.sound h
            rw [e2] at e1
            exact (hSS _).2 e1
      rcases h4M S hcl with h | h
      · left
        refine ⟨h, ?_⟩
        ext v'
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hv
        induction v' using Quotient.inductionOn with
        | h e =>
          have := (hSS e).2 hv
          rw [h] at this
          exact this
      · right
        refine ⟨h, ?_⟩
        ext v'
        simp only [Set.mem_univ, iff_true]
        induction v' using Quotient.inductionOn with
        | h e =>
          exact (hSS e).1 (by rw [h]; trivial)
    have hne : Nonempty (Quotient st) := ⟨Quotient.mk st hE.some⟩
    obtain ⟨t1, ht1, hc1, -⟩ := (bipartiteGraphFlows_holds p E (Fin M.n) (Quotient st) (fun e => e.1.1) (Quotient.mk st)).1 hconn hne
    have hpt : p ^ t = p ^ t1 := by
      rw [← hcard, Nat.card_congr eqv]
      convert hc1
    have htt : t = t1 := Nat.pow_right_injective hp.out.two_le hpt
    rw [Fintype.card_fin] at ht1
    rw [Nat.card_eq_fintype_card, htt]
    exact ht1
  · rw [not_nonempty_iff] at hE
    have hall : ∀ w : M.SpecialFibrePlace, M.Gd w := by
      intro w
      by_contra h
      exact hE.elim ⟨w, (mem_badPlaces_toFinset_iff M hfin w).2 h⟩
    have ht : t = 0 := by
      have h1 : Nat.card {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s} = 1 := by
        rw [Nat.card_eq_one_iff_unique]
        refine ⟨⟨fun s s' => Subtype.ext (funext fun w => by rw [s.2.1 w (hall w), s'.2.1 w (hall w)])⟩, ?_⟩
        exact ⟨⟨0, fun w _ => rfl, fun w => by simp, fun i => by simp⟩⟩
      rw [h1] at hcard
      exact (Nat.pow_eq_one.1 hcard.symm).resolve_left hp.out.one_lt.ne'
    have hn1 : M.n = 1 := by
      rcases h4M {⟨0, hn⟩} (fun w w' h hw => by rw [(hall w).1 w' h]; exact hw) with h | h
      · exact absurd (h ▸ Set.mem_singleton (⟨0, hn⟩ : Fin M.n)) (Set.notMem_empty _)
      · have : ∀ j : Fin M.n, j = ⟨0, hn⟩ := fun j => by
          have := h ▸ Set.mem_univ j
          exact this
        have hc := Fintype.card_le_one_iff.2 (fun a b => (this a).trans (this b).symm)
        rw [Fintype.card_fin] at hc
        omega
    have : IsEmpty (Quotient st) := ⟨fun q => by
      induction q using Quotient.inductionOn with
      | h e => exact hE.elim e⟩
    rw [Nat.card_of_isEmpty, Fintype.card_eq_zero, ht, hn1]

end
end PadicSections.G.LocalCurveModels.X
