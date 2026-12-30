import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaAndFrobenius.Places.Statement

namespace AbsoluteGrothendieck.FrobeniusInertiaGalois
open NumberField

variable {F Ω : Type} [Field F] [NormedField Ω] [IsUltrametricDist Ω]

theorem norm_embedding_ringOfIntegers_le_one (j : F →+* Ω) (a : 𝓞 F) : ‖j (a : F)‖ ≤ 1 := by
  have h1 : IsIntegral ℤ (j (a : F)) := by
    have := (RingOfIntegers.isIntegral_coe a).map j.toIntAlgHom
    simpa using this
  have h2 : IsIntegral (NormedField.valuation (K := Ω)).integer (j (a : F)) := h1.tower_top
  have h3 := (Valuation.integer.integers (NormedField.valuation (K := Ω))).mem_of_integral h2
  rw [Valuation.mem_integer_iff] at h3
  exact_mod_cast h3

def primeOfEmbedding₂ (j : F →+* Ω) : Ideal (𝓞 F) where
  carrier := {a | ‖j (a : F)‖ < 1}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, norm_mul] at *
    exact mul_lt_one_of_nonneg_of_lt_one_right (norm_embedding_ringOfIntegers_le_one j c) (norm_nonneg _) ha

theorem mem_primeOfEmbedding_iff₂ (j : F →+* Ω) (a : 𝓞 F) : a ∈ primeOfEmbedding₂ j ↔ ‖j (a : F)‖ < 1 := Iff.rfl

theorem not_mem_primeOfEmbedding_iff (j : F →+* Ω) (a : 𝓞 F) : a ∉ primeOfEmbedding₂ j ↔ ‖j (a : F)‖ = 1 := by
  rw [mem_primeOfEmbedding_iff₂, not_lt]
  exact ⟨fun h => le_antisymm (norm_embedding_ringOfIntegers_le_one j a) h, fun h => h.ge⟩

theorem primeOfEmbedding_isPrime (j : F →+* Ω) : (primeOfEmbedding₂ j).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one, not_mem_primeOfEmbedding_iff]; simp
  · intro a b h
    by_contra hh
    rw [not_or, not_mem_primeOfEmbedding_iff, not_mem_primeOfEmbedding_iff] at hh
    rw [mem_primeOfEmbedding_iff₂] at h
    simp only [map_mul, norm_mul] at h
    rw [hh.1, hh.2] at h
    simp at h

theorem natCast_mem_primeOfEmbedding (j : F →+* Ω) {p : ℕ} (hp : ‖(p : Ω)‖ < 1) : (p : 𝓞 F) ∈ primeOfEmbedding₂ j := by
  rw [mem_primeOfEmbedding_iff₂]; simpa using hp

theorem primeOfEmbedding_ne_bot [CharZero F] (j : F →+* Ω) {p : ℕ} (h0 : p.Prime) (hp : ‖(p : Ω)‖ < 1) :
    primeOfEmbedding₂ j ≠ ⊥ := by
  intro h
  have := natCast_mem_primeOfEmbedding j hp
  rw [h, Ideal.mem_bot] at this
  exact h0.ne_zero (by exact_mod_cast this)

theorem placeRestrictsToPrime_holds : PlaceRestrictsToPrime := by
  intro K A Ω _ _ _ _ _ _ p h0 hp j N
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap K N).injective
  exact ⟨primeOfEmbedding₂ (j.comp (algebraMap N A)), primeOfEmbedding_isPrime _, primeOfEmbedding_ne_bot _ h0 hp, natCast_mem_primeOfEmbedding _ hp,
    fun a => norm_embedding_ringOfIntegers_le_one (j.comp (algebraMap N A)) a, fun a => Iff.rfl⟩

end AbsoluteGrothendieck.FrobeniusInertiaGalois
