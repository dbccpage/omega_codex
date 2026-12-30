import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Uniqueness

namespace PadicSections
namespace G

open PadicSections.B

section
variable {k L T : Type} [Field k] [Field L] [Field T] [Algebra k L] [Algebra L T] [IsGalois L T]

theorem exists_canonicalCongruencesAt [IsAlgClosed k] (hL : IsFunField k L) {l : ℕ} (hl : l.Prime) (hlk : (l : k) ≠ 0)
    (hN : ∀ N : Subgroup (T ≃ₐ[L] T), N.Normal → IsOpen (N : Set (T ≃ₐ[L] T)) →
      ∃ a : ℕ, N.index = l ^ a)
    {z : ℕ → k} (hz : ∀ a : ℕ, IsPrimitiveRoot (z a) (l ^ a) ∧ z (a + 1) ^ l = z a)
    [CompactSpace (T ≃ₐ[L] T)]
    (W : ValuationSubring T) (hW : W ≠ ⊤) (hk : ∀ c : k, algebraMap L T (algebraMap k L c) ∈ W)
    (V : HPlace k L) (hV : W.comap (algebraMap L T) = V.1) {t : L} (ht : IsUnif V t) :
    ∃ σ : T ≃ₐ[L] T, canonicalCongruencesAt W l z t σ := by
  classical
  let ι := {K : IntermediateField L T // FiniteDimensional L K ∧ IsGalois L K}
  have hdat : ∀ K : ι, ∃ (π : T) (b c : ℕ), π ∈ K.1 ∧ π ≠ 0 ∧ W.valuation π < 1 ∧
      (∀ y ∈ K.1, y ≠ 0 → ∃ j : ℤ, W.valuation y = W.valuation π ^ j) ∧
      W.valuation (algebraMap L T t) = W.valuation π ^ (l ^ b) ∧
      (∀ w ∈ K.1, w ∈ W → ∃ c : k, W.valuation (w - algebraMap L T (algebraMap k L c)) < 1) ∧
      Nat.card (valuationDecompositionGroup (F' := L) (W.comap (algebraMap K.1 T))) = l ^ b ∧
      Nat.card (K.1 ≃ₐ[L] K.1) = l ^ c := fun K => by
    haveI := K.2.1; haveI := K.2.2
    exact exists_uniformizer_on_layer hL hl hN W hW hk V hV ht K.1
  choose π b c hπK hπ0 hπ1 hval hte hres hcard hc using hdat
  have ht1 := valuation_uniformizer_lt_one W V hV ht
  let F : ι → Set (T ≃ₐ[L] T) := fun K => {σ | (∀ x ∈ K.1, σ x ∈ W ↔ x ∈ W) ∧
    W.valuation (σ (π K) / π K - algebraMap L T (algebraMap k L (z (b K)))) < 1}
  have hne : ∀ K, (F K).Nonempty := fun K => by
    haveI := K.2.1; haveI := K.2.2
    obtain ⟨σ, h1, h2⟩ := exists_aut_uniformizer_quotient_congr W K.1 hk (hres K) (hπK K) (hπ0 K) (hval K) (hte K) ht1
      (hcard K) (hc K) (hz (c K)).1 (by push_cast; exact pow_ne_zero _ hlk) (hz (b K)).1
    exact ⟨σ, h1, h2⟩
  have hcl : ∀ K, IsClosed (F K) := fun K => by
    haveI := K.2.1
    apply isClosed_of_determined_on_finite_layer (F K) K.1
    intro σ σ' hag hσ
    refine ⟨fun x hx => by rw [← hag x hx]; exact hσ.1 x hx, ?_⟩
    show W.valuation (σ' (π K) / π K - _) < 1
    rw [← hag _ (hπK K)]; exact hσ.2
  have hsub : ∀ K K' : ι, K.1 ≤ K'.1 → F K' ⊆ F K := by
    intro K K' hle σ hσ
    haveI := K'.2.1; haveI := K'.2.2
    have hcan := canonical_congruences_of_uniformizer W K'.1 hk (hres K') (hπK K') (hπ0 K') (hπ1 K') (hval K') (hte K')
      hl.pos hz σ hσ.1 hσ.2
    refine ⟨fun x hx => hσ.1 x (hle hx), ?_⟩
    have := hcan (π K) (hle (hπK K)) (b K) 1 (hπ0 K) (valuation_pow_mul_zpow_neg_one_eq_one (hπ0 K) (hte K))
    rwa [zpow_one] at this
  have hdir : Directed (fun x1 x2 => x1 ⊇ x2) F := by
    intro K₁ K₂
    haveI := K₁.2.1; haveI := K₂.2.1
    obtain ⟨K₃, h3f, h3g, h13, h23⟩ := exists_finite_galois_layer_ge K₁.1 K₂.1
    exact ⟨⟨K₃, h3f, h3g⟩, hsub K₁ ⟨K₃, h3f, h3g⟩ h13, hsub K₂ ⟨K₃, h3f, h3g⟩ h23⟩
  haveI : Nonempty ι := by
    obtain ⟨K, h1, h2, -⟩ := exists_finite_galois_layer_mem (L := L) (0 : T)
    exact ⟨⟨K, h1, h2⟩⟩
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F hdir hne
    (fun K => (hcl K).isCompact) hcl
  refine ⟨σ, fun x => ?_, fun y a m hy0 hadm => ?_⟩
  · obtain ⟨K, h1, h2, hx⟩ := exists_finite_galois_layer_mem (L := L) x
    exact (Set.mem_iInter.1 hσ ⟨K, h1, h2⟩).1 x hx
  · obtain ⟨K, h1, h2, hy⟩ := exists_finite_galois_layer_mem (L := L) y
    haveI := h1; haveI := h2
    have hσK := Set.mem_iInter.1 hσ ⟨K, h1, h2⟩
    let K' : ι := ⟨K, h1, h2⟩
    exact canonical_congruences_of_uniformizer W K hk (hres K') (hπK K') (hπ0 K') (hπ1 K') (hval K') (hte K') hl.pos hz
      σ hσK.1 hσK.2 y hy a m hy0 hadm

end

end G
end PadicSections
