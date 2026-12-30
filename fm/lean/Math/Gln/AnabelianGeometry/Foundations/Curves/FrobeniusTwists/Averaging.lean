import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwists.Iteration

namespace PadicSections
namespace G
namespace FixedPlaceAsymptotics

open B WeilBoundSetting

section Fld
variable {k M : Type} [Field k] [Field M] [Algebra k M]

theorem adjoin_simple_stable_of_fixes_generator (σ : M ≃+* M) (hk : KeepsK (K := k) σ) (t : M) (ht : σ t = t) :
    ∀ x ∈ IntermediateField.adjoin k {t}, σ x ∈ IntermediateField.adjoin k {t} := by
  intro x hx
  have hle : (IntermediateField.adjoin k {t}).toSubfield ≤
      (IntermediateField.adjoin k {t}).toSubfield.comap σ.toRingHom := by
    rw [IntermediateField.adjoin_toSubfield]
    apply Subfield.closure_le.2
    rintro y (⟨c, rfl⟩ | hy)
    · obtain ⟨c', h⟩ := hk c
      change σ (algebraMap k M c) ∈ IntermediateField.adjoin k {t}
      rw [h]; exact IntermediateField.algebraMap_mem _ c'
    · rw [Set.mem_singleton_iff.1 hy]
      change σ t ∈ IntermediateField.adjoin k {t}
      rw [ht]; exact IntermediateField.mem_adjoin_simple_self k t
  exact hle hx

theorem apply_eq_self_of_mem_adjoin_simple (σ : M ≃+* M) (hk : ∀ c : k, σ (algebraMap k M c) = algebraMap k M c)
    (t : M) (ht : σ t = t) : ∀ x ∈ IntermediateField.adjoin k {t}, σ x = x := by
  intro x hx
  have hle : (IntermediateField.adjoin k {t}).toSubfield ≤
      RingHom.eqLocusField σ.toRingHom (RingHom.id M) := by
    rw [IntermediateField.adjoin_toSubfield]
    apply Subfield.closure_le.2
    rintro y (⟨c, rfl⟩ | hy)
    · exact hk c
    · rw [Set.mem_singleton_iff.1 hy]; exact ht
  exact hle hx

theorem constantPreservingAut_ext (s u : ConstantPreservingAut₃ k M) (h : ∀ x, s.σ x = u.σ x) : s = u := by
  cases s; cases u
  congr
  exact RingEquiv.ext h

theorem adjoin_generator_eq_top (t : M) :
    IntermediateField.adjoin k {(⟨t, IntermediateField.mem_adjoin_simple_self k t⟩ :
      IntermediateField.adjoin k {t})} = ⊤ := by
  apply eq_top_iff.2
  intro x _
  have hm : (IntermediateField.adjoin k {(⟨t, IntermediateField.mem_adjoin_simple_self k t⟩ :
      IntermediateField.adjoin k {t})}).map (IntermediateField.adjoin k {t}).val =
      IntermediateField.adjoin k {t} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  have hx : (x : M) ∈ (IntermediateField.adjoin k {(⟨t, IntermediateField.mem_adjoin_simple_self k t⟩ :
      IntermediateField.adjoin k {t})}).map (IntermediateField.adjoin k {t}).val := by
    rw [hm]; exact x.2
  obtain ⟨y, hy, hyx⟩ := hx
  have : y = x := Subtype.ext hyx
  rw [← this]; exact hy

end Fld

theorem average_mem_bounds {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℕ) (N A B : ℤ)
    (hs : ((∑ i, f i : ℕ) : ℤ) = (Fintype.card ι : ℤ) * N) (hlo : ∀ i, A ≤ f i)
    (hhi : ∀ i, (f i : ℤ) ≤ B) : A ≤ N ∧ N ≤ B := by
  have hc : (0 : ℤ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  push_cast at hs
  have h1 : ∑ i, A ≤ ∑ i, (f i : ℤ) := Finset.sum_le_sum fun i _ => hlo i
  have h2 : ∑ i, (f i : ℤ) ≤ ∑ i, B := Finset.sum_le_sum fun i _ => hhi i
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1 h2
  constructor
  · by_contra h; push_neg at h; nlinarith
  · by_contra h; push_neg at h; nlinarith

theorem card_mul_sub_le_of_sum_eq_of_le {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℕ) (S U : ℤ)
    (hs : ((∑ i, f i : ℕ) : ℤ) = (Fintype.card ι : ℤ) * S) (hhi : ∀ i, (f i : ℤ) ≤ U) (i : ι) :
    (Fintype.card ι : ℤ) * S - ((Fintype.card ι : ℤ) - 1) * U ≤ f i := by
  push_cast at hs
  have he := Finset.add_sum_erase Finset.univ (fun j => (f j : ℤ)) (Finset.mem_univ i)
  have h2 : ∑ j ∈ Finset.univ.erase i, (f j : ℤ) ≤ ∑ j ∈ Finset.univ.erase i, U :=
    Finset.sum_le_sum fun j _ => hhi j
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    nsmul_eq_mul] at h2
  have hc : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  push_cast [Nat.cast_sub hc] at h2
  linarith

end FixedPlaceAsymptotics
end G
end PadicSections
