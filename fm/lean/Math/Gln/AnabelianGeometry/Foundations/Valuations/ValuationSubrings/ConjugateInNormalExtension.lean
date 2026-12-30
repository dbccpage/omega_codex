import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections.G.ValuationConjugacyNormal

private lemma pow_mem_iff {L : Type} [Field L] (s : ValuationSubring L) (x : L) {m : ℕ}
    (hm : m ≠ 0) : x ^ m ∈ s ↔ x ∈ s := by
  rw [← s.valuation_le_one_iff, ← s.valuation_le_one_iff, map_pow]
  exact pow_le_one_iff_of_nonneg zero_le hm

theorem conj_normal {K L : Type} [Field K] [Field L] [Algebra K L] [Normal K L]
    (W₁ W₂ : ValuationSubring L) (h : ∀ a : K, algebraMap K L a ∈ W₁ ↔ algebraMap K L a ∈ W₂) :
    ∃ σ : L ≃ₐ[K] L, ∀ x : L, σ x ∈ W₂ ↔ x ∈ W₁ := by
  obtain ⟨q, hq⟩ := ExpChar.exists K
  set Ks := separableClosure K L
  have hG : IsGalois K Ks := separableClosure.isGalois K L
  obtain ⟨σ₀, hσ₀⟩ := PadicSections.K.S3ValT.main K Ks hG (W₁.comap (algebraMap Ks L)) (W₂.comap (algebraMap Ks L))
    (fun a => by
      simp only [ValuationSubring.mem_comap]
      exact h a)
  let σ : L ≃ₐ[K] L := σ₀.liftNormal L
  have hσ : ∀ y : Ks, σ (algebraMap Ks L y) = algebraMap Ks L (σ₀ y) := fun y =>
    AlgEquiv.liftNormal_commutes σ₀ L y
  have : ExpChar Ks q := expChar_of_injective_algebraMap (algebraMap K Ks).injective q
  have hq0 : q ≠ 0 := by
    rcases hq with _ | ⟨hp⟩
    · exact one_ne_zero
    · exact hp.ne_zero
  refine ⟨σ, fun x => ?_⟩
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem Ks q x
  have hn : q ^ n ≠ 0 := pow_ne_zero _ hq0
  rw [← pow_mem_iff W₂ _ hn, ← pow_mem_iff W₁ _ hn, ← map_pow, ← hy, hσ]
  have := hσ₀ y
  simpa only [ValuationSubring.mem_comap] using this

end PadicSections.G.ValuationConjugacyNormal
