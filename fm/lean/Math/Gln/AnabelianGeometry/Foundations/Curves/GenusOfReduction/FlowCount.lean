import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenusOfReduction.ReducedFunctions
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B

theorem finsum_mem_eq_sum_filter_subtype {α A : Type} [AddCommMonoid A] (B : Set α) [Fintype B] (f : α → A)
    (hf : ∀ x, x ∉ B → f x = 0) (C : Set α) :
    ∑ᶠ x ∈ C, f x = ∑ e : B with e.1 ∈ C, f e.1 := by
  rw [Finset.sum_filter]
  have e1 : (∑ e : B, if e.1 ∈ C then f e.1 else 0) = ∑ᶠ e : B, C.indicator f e.1 := by
    rw [finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    simp [Set.indicator_apply]
  rw [e1, finsum_set_coe_eq_finsum_mem (f := C.indicator f), finsum_mem_def, finsum_mem_def]
  congr 1
  funext x
  by_cases hx : x ∈ B
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    by_cases hC : x ∈ C
    · rw [Set.indicator_of_mem hC, hf x hx]
    · rw [Set.indicator_of_notMem hC]

section F
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem not_good_of_equiv_of_not_good (hSm : Equivalence M.SameChartValues) {w w' : M.SpecialFibrePlace} (hw : ¬ M.Gd w) (hs : M.SameChartValues w w') :
    ¬ M.Gd w' := fun h => hw ((h.1 w (hSm.symm hs)) ▸ h)

theorem flows_equiv_graph_flows (hSm : Equivalence M.SameChartValues) [Fintype {w : M.SpecialFibrePlace | ¬ M.Gd w}] (p : ℕ) :
    Nat.card {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s} =
      Nat.card {s : {w : M.SpecialFibrePlace | ¬ M.Gd w} → ZMod p //
        (∀ v, ∑ e with (Quotient.mk (BadPlaceSetoid₂ M hSm) e) = v, s e = 0) ∧
          ∀ v, ∑ e with e.1.1 = v, s e = 0} := by
  have hcl : ∀ e : {w : M.SpecialFibrePlace | ¬ M.Gd w}, ∀ e' : {w : M.SpecialFibrePlace | ¬ M.Gd w}, (Quotient.mk (BadPlaceSetoid₂ M hSm) e' = Quotient.mk _ e) ↔
      e'.1 ∈ {w' | M.SameChartValues e.1 w'} := by
    intro e e'
    rw [Quotient.eq]
    exact ⟨fun h => hSm.symm h, fun h => hSm.symm h⟩
  have hpt : ∀ (i : Fin M.n) (e : {w : M.SpecialFibrePlace | ¬ M.Gd w}), e.1.1 = i ↔ e.1 ∈ Set.range (Sigma.mk i) := by
    intro i e; rw [Set.range_sigmaMk]; rfl
  have hpart : ∀ (s : M.SpecialFibrePlace → ZMod p), (∀ w, w ∉ {w : M.SpecialFibrePlace | ¬ M.Gd w} → s w = 0) → ∀ i,
      ∑ᶠ W, s ⟨i, W⟩ = ∑ e : {w : M.SpecialFibrePlace | ¬ M.Gd w} with e.1.1 = i, s e.1 := by
    intro s hs i
    rw [← finsum_mem_range (f := s) sigma_mk_injective, finsum_mem_eq_sum_filter_subtype {w : M.SpecialFibrePlace | ¬ M.Gd w} s hs]
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((hpt i e).2 h1) h2
    · exact absurd ((hpt i e).1 h2) h1
    · rfl
  refine Nat.card_congr ⟨fun s => ⟨fun e => s.1 e.1, ?_, ?_⟩,
    fun s => ⟨fun w => if h : ¬ M.Gd w then s.1 ⟨w, h⟩ else 0, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro v
    induction v using Quotient.inductionOn with
    | h e =>
      have h0 := s.2.2.1 e.1
      have hs0 : ∀ w, w ∉ {w : M.SpecialFibrePlace | ¬ M.Gd w} → s.1 w = 0 := fun w hw => s.2.1 w (not_not.1 hw)
      rw [finsum_mem_eq_sum_filter_subtype {w : M.SpecialFibrePlace | ¬ M.Gd w} s.1 hs0] at h0
      refine Eq.trans ?_ h0
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun e' _ => ?_)
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((hcl e e').1 h1) h2
      · exact absurd ((hcl e e').2 h2) h1
      · rfl
  · intro i
    beta_reduce
    have hs0 : ∀ w, w ∉ {w : M.SpecialFibrePlace | ¬ M.Gd w} → s.1 w = 0 := fun w hw => s.2.1 w (not_not.1 hw)
    rw [← hpart s.1 hs0 i]
    exact s.2.2.2 i
  · intro w hw
    beta_reduce
    rw [dif_neg (not_not.2 hw)]
  · intro w
    have hs0 : ∀ w', w' ∉ {w : M.SpecialFibrePlace | ¬ M.Gd w} → (fun w => if h : ¬ M.Gd w then s.1 ⟨w, h⟩ else 0) w' = 0 :=
      fun w' hw' => dif_neg hw'
    beta_reduce
    by_cases hw : M.Gd w
    · have e : {w' | M.SameChartValues w w'} = {w} := by
        ext w'
        exact ⟨fun h => hw.1 w' h, fun h => by rw [h]; exact hSm.refl _⟩
      rw [e, finsum_mem_singleton, dif_neg (not_not.2 hw)]
    · rw [finsum_mem_eq_sum_filter_subtype {w : M.SpecialFibrePlace | ¬ M.Gd w} _ hs0]
      have h1 := s.2.1 (Quotient.mk _ ⟨w, hw⟩)
      refine Eq.trans ?_ h1
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun e' _ => ?_)
      rw [dif_pos (show ¬ M.Gd e'.1 from e'.2)]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((hcl ⟨w, hw⟩ e').2 h1) h2
      · exact absurd ((hcl ⟨w, hw⟩ e').1 h2) h1
      · rfl
  · intro i
    have hs0 : ∀ w', w' ∉ {w : M.SpecialFibrePlace | ¬ M.Gd w} → (fun w => if h : ¬ M.Gd w then s.1 ⟨w, h⟩ else 0) w' = 0 :=
      fun w' hw' => dif_neg hw'
    beta_reduce
    rw [hpart _ hs0 i]
    refine Eq.trans ?_ (s.2.2 i)
    refine Finset.sum_congr rfl (fun e _ => ?_)
    exact dif_pos (show ¬ M.Gd e.1 from e.2)
  · intro s
    apply Subtype.ext
    funext w
    by_cases hw : M.Gd w
    · simp only
      rw [dif_neg (not_not.2 hw), s.2.1 w hw]
    · simp only
      rw [dif_pos hw]
  · intro s
    apply Subtype.ext
    funext e
    exact dif_pos (show ¬ M.Gd e.1 from e.2)

theorem flow_rank_add_card_classes_add_components (hM4 : M4) (hFL : GraphFlowStatement) (hSm : Equivalence M.SameChartValues) [Fintype {w : M.SpecialFibrePlace | ¬ M.Gd w}]
    [Fintype (Quotient (BadPlaceSetoid₂ M hSm))] (p t : ℕ) (hp : p.Prime) (hn : 0 < M.n)
    (ht : Nat.card {s : M.SpecialFibrePlace → ZMod p // M.IsFlow₂ s} = p ^ t) :
    t + Fintype.card (Quotient (BadPlaceSetoid₂ M hSm)) + M.n = Fintype.card {w : M.SpecialFibrePlace | ¬ M.Gd w} + 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hconn : ∀ (S : Set (Quotient (BadPlaceSetoid₂ M hSm))) (S' : Set (Fin M.n)),
      (∀ e : {w : M.SpecialFibrePlace | ¬ M.Gd w}, Quotient.mk _ e ∈ S ↔ e.1.1 ∈ S') →
        (S = ∅ ∧ S' = ∅) ∨ (S = Set.univ ∧ S' = Set.univ) := by
    intro S S' h
    have hcl : ∀ w w' : M.SpecialFibrePlace, M.SameChartValues w w' → w.1 ∈ S' → w'.1 ∈ S' := by
      intro w w' hs hw
      by_cases hg : M.Gd w
      · rw [hg.1 w' hs]; exact hw
      · have hg' := not_good_of_equiv_of_not_good M hSm hg hs
        have h1 := (h ⟨w, hg⟩).2 hw
        have e : (Quotient.mk (BadPlaceSetoid₂ M hSm) ⟨w, hg⟩) = Quotient.mk _ ⟨w', hg'⟩ :=
          Quotient.sound hs
        rw [e] at h1
        exact (h ⟨w', hg'⟩).1 h1
    rcases hM4 l Ω κ F b M S' hcl with h0 | h0
    · left
      refine ⟨Set.eq_empty_iff_forall_notMem.2 (fun v hv => ?_), h0⟩
      obtain ⟨e, rfl⟩ := Quotient.exists_rep v
      have := (h e).1 hv
      rw [h0] at this
      exact this
    · right
      refine ⟨Set.eq_univ_iff_forall.2 (fun v => ?_), h0⟩
      obtain ⟨e, rfl⟩ := Quotient.exists_rep v
      exact (h e).2 (by rw [h0]; trivial)
  obtain ⟨t', h1, h2, -⟩ := (hFL p {w : M.SpecialFibrePlace | ¬ M.Gd w} (Quotient (BadPlaceSetoid₂ M hSm)) (Fin M.n)
    (Quotient.mk _) (fun e => e.1.1)).1 hconn ⟨⟨0, hn⟩⟩
  have h3 := flows_equiv_graph_flows M hSm p
  rw [ht] at h3
  have h4 : p ^ t = p ^ t' := by
    refine h3.trans ?_
    convert h2
  have htt : t = t' := Nat.pow_right_injective hp.two_le h4
  rw [Fintype.card_fin] at h1
  omega
end F
end PadicSections.G.LocalCurveModels
