import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.Transfer.CyclicEmbedding

namespace PadicSections
namespace G

noncomputable def zmodPowEmbeddingMul (l b c : ℕ) (hbc : b ≤ c) :
    Multiplicative (ZMod (l ^ b)) →* Multiplicative (ZMod (l ^ c)) :=
  AddMonoidHom.toMultiplicative (zmodPowEmbedding l b c hbc)

theorem zmodPowEmbeddingMul_inj (l b c : ℕ) (hl : 0 < l) (hbc : b ≤ c) :
    Function.Injective (zmodPowEmbeddingMul l b c hbc) := by
  intro x y h
  have := zmodPowEmbedding_inj l b c hl hbc (congrArg Multiplicative.toAdd h)
  exact this

theorem zmodPowEmbeddingMul_onto (l b c : ℕ) (hl : 0 < l) (hbc : b ≤ c)
    (y : Multiplicative (ZMod (l ^ c))) (hy : y ^ (l ^ b) = 1) :
    y ∈ (zmodPowEmbeddingMul l b c hbc).range := by
  have h2 : (l ^ b : ℕ) • y.toAdd = 0 := by
    rw [← toAdd_pow, hy]; rfl
  obtain ⟨x, hx⟩ := zmodPowEmbedding_onto l b c hl hbc y.toAdd h2
  exact ⟨Multiplicative.ofAdd x, by
    change Multiplicative.ofAdd (zmodPowEmbedding l b c hbc x) = y
    rw [hx]; rfl⟩

theorem multiplicative_zmod_pow_eq_one₂ (l b : ℕ) (x : Multiplicative (ZMod (l ^ b))) :
    x ^ (l ^ b) = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rfl

theorem exists_zmodPowEmbeddingMul_comp_eq {P : Type} [Group P] (l b c : ℕ) (hl : 0 < l) (hbc : b ≤ c)
    (ψ : P →* Multiplicative (ZMod (l ^ c))) (hψ : ∀ p, ψ p ^ (l ^ b) = 1) :
    ∃ χ : P →* Multiplicative (ZMod (l ^ b)),
      (zmodPowEmbeddingMul l b c hbc).comp χ = ψ := by
  have hι := zmodPowEmbeddingMul_inj l b c hl hbc
  refine ⟨(MonoidHom.ofInjective hι).symm.toMonoidHom.comp
    (ψ.codRestrict _ (fun p => zmodPowEmbeddingMul_onto l b c hl hbc _ (hψ p))), ?_⟩
  ext p
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [MonoidHom.apply_ofInjective_symm hι]
  rfl

theorem ker_zmodPowEmbeddingMul_comp {P : Type} [Group P] (l b c : ℕ) (hl : 0 < l) (hbc : b ≤ c)
    (χ : P →* Multiplicative (ZMod (l ^ b))) :
    ((zmodPowEmbeddingMul l b c hbc).comp χ).ker = χ.ker := by
  ext p
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply]
  exact (map_eq_one_iff _ (zmodPowEmbeddingMul_inj l b c hl hbc))

theorem card_characters_killed_by_pow {P : Type} [Group P] [TopologicalSpace P] (l b c : ℕ)
    (hl : 0 < l) (hbc : b ≤ c)
    [Finite {χ : P →* Multiplicative (ZMod (l ^ b)) // IsOpen ((χ.ker : Subgroup P) : Set P)}] :
    Nat.card {ψ : {ψ : P →* Multiplicative (ZMod (l ^ c)) //
        IsOpen ((ψ.ker : Subgroup P) : Set P)} // ∀ p, ψ.1 p ^ (l ^ b) = 1} ≤
      Nat.card {χ : P →* Multiplicative (ZMod (l ^ b)) //
        IsOpen ((χ.ker : Subgroup P) : Set P)} := by
  refine Nat.card_le_card_of_surjective
    (fun χ => ⟨⟨(zmodPowEmbeddingMul l b c hbc).comp χ.1, by
        rw [ker_zmodPowEmbeddingMul_comp l b c hl hbc]; exact χ.2⟩, fun p => by
        rw [MonoidHom.comp_apply, ← map_pow, multiplicative_zmod_pow_eq_one₂, map_one]⟩) ?_
  rintro ⟨⟨ψ, hψo⟩, hψ⟩
  obtain ⟨χ, hχ⟩ := exists_zmodPowEmbeddingMul_comp_eq l b c hl hbc ψ hψ
  refine ⟨⟨χ, ?_⟩, ?_⟩
  · rw [← ker_zmodPowEmbeddingMul_comp l b c hl hbc, hχ]; exact hψo
  · simp only [hχ]

end G
end PadicSections
