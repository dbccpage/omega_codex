import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.OneStepLinearAlgebra

noncomputable section

namespace PadicSections
namespace G

open Submodule PadicSections.K

variable {k X M Y : Type*} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup M] [Module k M]
  [AddCommGroup Y] [Module k Y]

theorem annihilatorOfSupRange_anti (ι : M →ₗ[k] X) (dg : Y →ₗ[k] X) {A B : Submodule k X} (h : A ≤ B) :
    AnnihilatorOfSupRange ι dg B ≤ AnnihilatorOfSupRange ι dg A :=
  fun _ hω a ha => hω a (sup_le_sup_right h _ ha)

theorem span_range_eq_span_castSucc_sup_last {n : ℕ} (e : Fin (n + 1) → X) :
    span k (Set.range e) = span k (Set.range (e ∘ Fin.castSucc)) ⊔ span k {e (Fin.last n)} := by
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact mem_sup_right (mem_span_singleton_self _)
    · exact mem_sup_left (subset_span ⟨j, rfl⟩)
  · refine sup_le (span_mono ?_) (span_le.2 (Set.singleton_subset_iff.2 (subset_span ⟨_, rfl⟩)))
    rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩

theorem finrank_annihilatorOfSupRange_sup_span (ι : M →ₗ[k] X) (dg : Y →ₗ[k] X) : ∀ (n : ℕ) (A : Submodule k X)
    (e : Fin n → X), FiniteDimensional k ((A ⊔ span k (Set.range e)).comap dg) →
    (∀ i, e i ∈ LinearMap.range ι) → (∀ c : Fin n → k, ∑ i, c i • e i ∈ A → c = 0) →
    (FiniteDimensional k (AnnihilatorOfSupRange ι dg A) ↔
        FiniteDimensional k (AnnihilatorOfSupRange ι dg (A ⊔ span k (Set.range e)))) ∧
      (FiniteDimensional k (AnnihilatorOfSupRange ι dg (A ⊔ span k (Set.range e))) →
        Module.finrank k (AnnihilatorOfSupRange ι dg A) +
            Module.finrank k ((A ⊔ span k (Set.range e)).comap dg) =
          Module.finrank k (AnnihilatorOfSupRange ι dg (A ⊔ span k (Set.range e))) +
            Module.finrank k (A.comap dg) + n) := by
  intro n
  induction n with
  | zero =>
    intro A e _ _ _
    have h : span k (Set.range e) = ⊥ := by
      rw [Set.range_eq_empty e, span_empty]
    rw [h, sup_bot_eq]
    exact ⟨Iff.rfl, fun _ => by omega⟩
  | succ n ih =>
    intro A e hfin hι hind
    set e' : Fin n → X := e ∘ Fin.castSucc with he'
    set el := e (Fin.last n) with hel
    set A2 := A ⊔ span k (Set.range e') with hA2
    have hA3 : A ⊔ span k (Set.range e) = A2 ⊔ span k {el} := by
      rw [span_range_eq_span_castSucc_sup_last, hA2, sup_assoc]
    rw [hA3] at hfin ⊢
    have hfin2 : FiniteDimensional k (A2.comap dg) :=
      Submodule.finiteDimensional_of_le (comap_mono (le_sup_left : A2 ≤ A2 ⊔ span k {el}))
    have hind' : ∀ c : Fin n → k, ∑ i, c i • e' i ∈ A → c = 0 := by
      intro c hc
      have h0 := hind (Fin.snoc c 0) (by
        rw [Fin.sum_univ_castSucc]
        simpa [Fin.snoc_castSucc, Fin.snoc_last, he'] using hc)
      funext j
      have := congrFun h0 (Fin.castSucc j)
      simpa [Fin.snoc_castSucc] using this
    obtain ⟨ih1, ih2⟩ := ih A e' hfin2 (fun i => hι _) hind'
    rw [← hA2] at ih1 ih2
    have hne : el ∉ A2 := by
      intro h
      obtain ⟨a, ha, y, hy, hsum⟩ := mem_sup.1 h
      obtain ⟨d, rfl⟩ := (mem_span_range_iff_exists_fun k).1 hy
      have h0 := hind (Fin.snoc (-d) 1) (by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, one_smul, Pi.neg_apply, neg_smul,
          Finset.sum_neg_distrib]
        have : -∑ x, d x • e (Fin.castSucc x) + e (Fin.last n) = a := by
          have hs := hsum
          simp only [he', hel, Function.comp_apply] at hs
          rw [← hs]; abel
        rw [this]; exact ha)
      have := congrFun h0 (Fin.last n)
      simp [Fin.snoc_last] at this
    obtain ⟨e'', he''⟩ := hι (Fin.last n)
    rcases sup_span_comap_annihilator_dichotomy ι dg A2 el e'' he'' hne with ⟨hl, hO⟩ | ⟨hl, ω₀, h0, h0n, hspan⟩
    · rw [hO]
      refine ⟨ih1, fun hf => ?_⟩
      have := ih2 hf
      rw [hl]; omega
    · have heq : AnnihilatorOfSupRange ι dg A2 = AnnihilatorOfSupRange ι dg (A2 ⊔ span k {el}) ⊔ span k {ω₀} := by
        apply le_antisymm
        · intro ω hω
          obtain ⟨c, hc⟩ := hspan ω hω
          rw [← sub_add_cancel ω (c • ω₀)]
          exact add_mem_sup hc (smul_mem _ c (mem_span_singleton_self ω₀))
        · exact sup_le (annihilatorOfSupRange_anti ι dg le_sup_left) ((span_singleton_le_iff_mem _ _).2 h0)
      have hiff : FiniteDimensional k (AnnihilatorOfSupRange ι dg A2) ↔
          FiniteDimensional k (AnnihilatorOfSupRange ι dg (A2 ⊔ span k {el})) := by
        constructor
        · intro h; exact Submodule.finiteDimensional_of_le (annihilatorOfSupRange_anti ι dg le_sup_left)
        · intro h; rw [heq]; infer_instance
      refine ⟨ih1.trans hiff, fun hf => ?_⟩
      have hne0 : ω₀ ≠ 0 := fun h => h0n (h ▸ zero_mem _)
      have hinf : AnnihilatorOfSupRange ι dg (A2 ⊔ span k {el}) ⊓ span k {ω₀} = ⊥ :=
        disjoint_iff.1 (disjoint_span_singleton.2 fun h => absurd h h0n)
      have hr2 := finrank_sup_add_finrank_inf_eq (AnnihilatorOfSupRange ι dg (A2 ⊔ span k {el})) (span k {ω₀})
      rw [hinf, finrank_bot, finrank_span_singleton hne0, add_zero, ← heq] at hr2
      have := ih2 (hiff.2 hf)
      rw [hl]; omega

end G
end PadicSections
