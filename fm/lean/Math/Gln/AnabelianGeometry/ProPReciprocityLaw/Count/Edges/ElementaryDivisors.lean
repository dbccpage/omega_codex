import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Edges
open Submodule

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

lemma exists_primitive_relation {ι : Type} [Fintype ι] {Λ : Submodule O (ι → O)} {c : O} {v : ι → O}
    (hv : c • v ∉ Λ) : ∃ a : ι → O, (∃ k, IsUnit (a k)) ∧ ∀ w ∈ Λ, c ∣ ∑ k, a k * w k := by
  classical
  obtain ⟨n, b⟩ := Λ.smithNormalForm (Pi.basisFun O ι)
  obtain ⟨k, hk⟩ : ∃ k, c • b.bM k ∉ Λ := by
    contrapose! hv
    rw [← b.bM.sum_repr v, Finset.smul_sum]
    exact sum_mem fun k _ => smul_comm (b.bM.repr v k) c (b.bM k) ▸ Λ.smul_mem _ (hv k)
  obtain ⟨a, ha⟩ : ∃ a : ι → O, ∀ w, b.bM.repr w k = ∑ k, a k * w k :=
    ⟨_, fun w => ((b.bM.coord k).pi_apply_eq_sum_univ w).trans
      (Finset.sum_congr rfl fun _ _ => mul_comm _ _)⟩
  refine ⟨a, ?_, fun w hw => ?_⟩
  · have : IsUnit (∑ i, a i * b.bM k i) := by simp [← ha]
    obtain ⟨i, -, hi⟩ := IsLocalRing.exists_of_isUnit_sum this
    exact ⟨i, isUnit_of_mul_isUnit_left hi⟩
  rw [← ha]
  by_cases h : k ∈ Set.range b.f
  · obtain ⟨i, rfl⟩ := h
    rw [b.repr_apply_embedding_eq_repr_smul ⟨w, hw⟩, map_smul]
    refine ((ValuationRing.dvd_total c (b.a i)).resolve_right ?_).mul_right _
    rintro ⟨u, rfl⟩
    rw [mul_comm, mul_smul, ← b.snf] at hk
    exact hk (Λ.smul_mem _ (b.bN i).2)
  · rw [b.repr_eq_zero_of_notMem_range ⟨w, hw⟩ h]
    exact dvd_zero _

theorem exists_coordinates {S Γ : Type} [Fintype S] (x : Γ → S → O) (G : Set Γ) (c : O) (ρ : ℕ)
    (h : ∀ s : Fin (ρ + 1) → S, ∃ v, c • v ∉ span O {w | ∃ γ ∈ G, w = x γ ∘ s}) :
    ∃ J : Finset S, J.card ≤ ρ ∧ ∀ s, ∃ a : S → O, ∀ γ ∈ G, c ∣ x γ s - ∑ k ∈ J, a k * x γ k := by
  classical
  let y (s : S) (γ : Γ) := x γ s
  let W (J : Finset S) : Submodule O (Γ → O) := span O (y '' J) ⊔ pi G fun _ => Ideal.span {c}
  have hW {J s} (hs : s ∈ J) : y s ∈ W J := mem_sup_left (subset_span ⟨s, hs, rfl⟩)
  obtain ⟨J, hJ, hmin⟩ := exists_minimal_of_wellFoundedLT (fun J => ∀ s, y s ∈ W J)
    ⟨.univ, fun s => hW (Finset.mem_univ s)⟩
  refine ⟨J, ?_, fun s => ?_⟩
  · by_contra! hρ
    obtain ⟨s⟩ : Nonempty (Fin (ρ + 1) ↪ J) := Function.Embedding.nonempty_of_card_le (by simpa)
    obtain ⟨v, hv⟩ := h fun k => s k
    obtain ⟨a, ⟨k, hk⟩, ha⟩ := exists_primitive_relation hv
    have hs : ∑ i, a i • y (s i) ∈ W (J.erase (s k)) := mem_sup_right fun γ hγ =>
      Ideal.mem_span_singleton.2 (by simpa [y] using ha _ (subset_span ⟨γ, hγ, rfl⟩))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Submodule.add_mem_iff_left _
      (sum_mem fun i hi => smul_mem _ _ (hW (by simpa using hi))), smul_mem_iff_of_isUnit _ hk] at hs
    have hle : W J ≤ W (J.erase (s k)) := sup_le (span_le.2 <| by
      rintro _ ⟨t, ht, rfl⟩
      by_cases htk : t = s k
      exacts [htk ▸ hs, hW (Finset.mem_erase.2 ⟨htk, ht⟩)]) le_sup_right
    exact Finset.notMem_erase _ _ (hmin (fun t => hle (hJ t)) (Finset.erase_subset _ _) (s k).2)
  · obtain ⟨w, hw, z, hz, hs⟩ := mem_sup.1 (hJ s)
    obtain ⟨a, rfl⟩ := (mem_span_image_finset_iff_exists_fun' O).1 hw
    obtain rfl := eq_sub_of_add_eq' hs
    exact ⟨a, fun γ hγ => by simpa [y] using Ideal.mem_span_singleton.1 (hz γ hγ)⟩

end MainClauses.AnabelianReciprocity.ProP.Count.Edges
