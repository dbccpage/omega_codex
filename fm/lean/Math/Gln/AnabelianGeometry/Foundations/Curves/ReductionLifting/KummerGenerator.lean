import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace PadicSections
namespace G
open Polynomial IntermediateField

theorem exists_isPrimitiveRoot_of_algebra {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (l : ℕ)
    (hl : (l : k) ≠ 0) : ∃ ζ : L, IsPrimitiveRoot ζ l := by
  have : NeZero (l : k) := ⟨hl⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k l
  exact ⟨_, hζ.map_of_injective (algebraMap k L).injective⟩

theorem exists_kummer_generator_of_prime_finrank {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] {l : ℕ} (hl : l.Prime) (hd : Module.finrank K L = l) {ζ : K}
    (hζ : IsPrimitiveRoot ζ l) : ∃ α : L, ∃ g : K, α ^ l = algebraMap K L g ∧ K⟮α⟯ = ⊤ := by
  have hK : (primitiveRoots (Module.finrank K L) K).Nonempty :=
    ⟨ζ, (mem_primitiveRoots (hd ▸ hl.pos)).2 (hd ▸ hζ)⟩
  have hcyc : IsCyclic Gal(L/K) := by
    have : Fact l.Prime := ⟨hl⟩
    apply isCyclic_of_prime_card (p := l)
    rw [IsGalois.card_aut_eq_finrank, hd]
  have h02 := (isCyclic_tfae K L hK).out 1 3
  obtain ⟨α, ⟨g, hg⟩, hα⟩ := h02.1 (And.intro inferInstance hcyc)
  exact ⟨α, g, by rw [← hd, hg], hα⟩

theorem not_pow_of_kummer_generator {K L : Type} [Field K] [Field L] [Algebra K L] {l : ℕ} (hl : l.Prime)
    (hd : Module.finrank K L = l) {ζ : K} (hζ : IsPrimitiveRoot ζ l) {α : L} {g : K}
    (hα : α ^ l = algebraMap K L g) (hgen : K⟮α⟯ = ⊤) : ∀ d : K, d ^ l ≠ g := by
  intro d hdg
  have hbot : K⟮α⟯ ≠ ⊥ := by
    rw [hgen]; intro h
    have := bot_eq_top_iff_finrank_eq_one.1 h.symm
    rw [hd] at this; exact hl.one_lt.ne' this
  apply hbot
  rw [adjoin_simple_eq_bot_iff]
  by_cases hd0 : d = 0
  · have : α ^ l = 0 := by rw [hα, ← hdg, hd0, zero_pow hl.ne_zero, map_zero]
    rw [pow_eq_zero_iff hl.ne_zero] at this
    rw [this]; exact zero_mem _
  have hd0' : algebraMap K L d ≠ 0 := (_root_.map_ne_zero _).2 hd0
  have hω : (α / algebraMap K L d) ^ l = 1 := by
    rw [div_pow, hα, ← hdg, map_pow, div_self (pow_ne_zero _ hd0')]
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective (algebraMap K L).injective).eq_pow_of_pow_eq_one hω
  have : α = algebraMap K L (ζ ^ i * d) := by
    rw [map_mul, map_pow, hi, div_mul_cancel₀ _ hd0']
  rw [this]; exact IntermediateField.algebraMap_mem _ _

end G
end PadicSections
