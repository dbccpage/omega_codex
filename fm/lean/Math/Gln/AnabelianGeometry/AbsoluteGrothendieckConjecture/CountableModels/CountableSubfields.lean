import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.SetTheory.Cardinal.Subfield
import Mathlib.Algebra.AlgebraicCard
import Mathlib.RingTheory.Algebraic.Cardinality

namespace AbsoluteGrothendieck.CurveSpreadingOut.CountableModels₂
open Polynomial IntermediateField

theorem fin_c {k F : Type} [Field k] [Field F] (a : k →+* F) (S : Set F) {z : F}
    (hz : z ∈ Subfield.closure (Set.range a ∪ S)) :
    ∃ c : Set k, c.Countable ∧ z ∈ Subfield.closure (a '' c ∪ S) := by
  have mono : ∀ {c d : Set k} {y : F}, c ⊆ d → y ∈ Subfield.closure (a '' c ∪ S) →
      y ∈ Subfield.closure (a '' d ∪ S) := fun h hy =>
    Subfield.closure_mono (Set.union_subset_union_left _ (Set.image_mono h)) hy
  induction hz using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with ⟨b, rfl⟩ | hx
    · exact ⟨{b}, Set.countable_singleton b, Subfield.subset_closure (Or.inl ⟨b, rfl, rfl⟩)⟩
    · exact ⟨∅, Set.countable_empty, Subfield.subset_closure (Or.inr hx)⟩
  | one => exact ⟨∅, Set.countable_empty, one_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, c1, c2⟩ := hx
    obtain ⟨d, d1, d2⟩ := hy
    exact ⟨c ∪ d, c1.union d1, add_mem (mono Set.subset_union_left c2) (mono Set.subset_union_right d2)⟩
  | neg x _ hx =>
    obtain ⟨c, c1, c2⟩ := hx
    exact ⟨c, c1, neg_mem c2⟩
  | inv x _ hx =>
    obtain ⟨c, c1, c2⟩ := hx
    exact ⟨c, c1, inv_mem c2⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c, c1, c2⟩ := hx
    obtain ⟨d, d1, d2⟩ := hy
    exact ⟨c ∪ d, c1.union d1, mul_mem (mono Set.subset_union_left c2) (mono Set.subset_union_right d2)⟩

theorem cnt_c {k F I : Type} [Field k] [Field F] [Countable I] (a : k →+* F) (S : Set F) (z : I → F)
    (hz : ∀ y : F, y ∈ Subfield.closure (Set.range a ∪ S)) :
    ∃ c : Set k, c.Countable ∧ ∀ d : Set k, c ⊆ d → ∀ i : I, z i ∈ Subfield.closure (a '' d ∪ S) := by
  choose c c1 c2 using fun i : I => fin_c a S (hz (z i))
  exact ⟨⋃ i : I, c i, Set.countable_iUnion c1, fun d hd i => Subfield.closure_mono
    (Set.union_subset_union_left _ (Set.image_mono ((Set.subset_iUnion c i).trans hd))) (c2 i)⟩

theorem rat_mem {k F : Type} [Field k] [Field F] (ψ : RatFunc k →+* F) (H : Subfield F)
    (h1 : ∀ c : k, ψ (algebraMap k (RatFunc k) c) ∈ H) (h2 : ψ RatFunc.X ∈ H) (g : RatFunc k) : ψ g ∈ H := by
  have : (⊤ : IntermediateField k (RatFunc k)) ≤ (H.comap ψ).toIntermediateField h1 := by
    rw [← RatFunc.adjoin_X, adjoin_simple_le_iff]
    exact h2
  exact this mem_top

theorem cnt_closure {k : Type} [Field k] {c : Set k} (hc : c.Countable) : Countable (Subfield.closure c) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  exact (Subfield.cardinalMk_closure_le_max c).trans (max_le hc.le_aleph0 le_rfl)

theorem ex_sub {k : Type} [Field k] [IsAlgClosed k] {c : Set k} (hc : c.Countable) :
    ∃ k₀ : Subfield k, Countable k₀ ∧ IsAlgClosed k₀ ∧ c ⊆ k₀ := by
  have h1 := cnt_closure hc
  refine ⟨(algebraicClosure (Subfield.closure c) k).toSubfield, ?_,
    (algebraicClosure.isAlgClosure (Subfield.closure c) k).isAlgClosed, fun x hx => ?_⟩
  · show Countable (algebraicClosure (Subfield.closure c) k)
    rw [← Cardinal.mk_le_aleph0_iff] at h1 ⊢
    exact (Algebra.IsAlgebraic.cardinalMk_le_max (Subfield.closure c) _).trans (max_le h1 le_rfl)
  · exact (algebraicClosure (Subfield.closure c) k).algebraMap_mem ⟨x, Subfield.subset_closure hx⟩

theorem desc0 {K₀ K F : Type} [Field K₀] [Field K] [Field F] [Algebra K₀ K] [Algebra K F] [Algebra K₀ F]
    [IsScalarTower K₀ K F] [FiniteDimensional K F] {α : F} (hα : K⟮α⟯ = ⊤)
    (hl : ∀ n : ℕ, (minpoly K α).coeff n ∈ Set.range (algebraMap K₀ K)) :
    FiniteDimensional K₀ K₀⟮α⟯ ∧ Module.finrank K F = Module.finrank K₀ K₀⟮α⟯ := by
  have hi : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have hl' : minpoly K α ∈ lifts (algebraMap K₀ K) := (lifts_iff_coeff_lifts _).mpr hl
  obtain ⟨p, p1, -, p2⟩ := lifts_and_natDegree_eq_and_monic hl' (minpoly.monic hi)
  have h0 : IsIntegral K₀ α := ⟨p, p2, by
    rw [← aeval_def, ← aeval_map_algebraMap K, p1, minpoly.aeval]⟩
  refine ⟨adjoin.finiteDimensional h0, ?_⟩
  rw [adjoin.finrank h0, ← finrank_top', ← hα, adjoin.finrank hi, ← minpoly.map_algebraMap h0 hl',
    natDegree_map]

end AbsoluteGrothendieck.CurveSpreadingOut.CountableModels₂
