import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuationInvariance.Transport

namespace PadicSections
namespace G

theorem gauss_valuation_invariance_key {k L A F M K : Type} [Field k] [Field L] [Field A] [Field F] [Field M]
    [Field K] [Algebra k L] [Algebra k A] [Algebra A F] [Algebra L F] [Algebra F M] [Algebra L K]
    (O : ValuationSubring A) (V : ValuationSubring F) (B : ValuationSubring M)
    (hcomap : B.comap (algebraMap F M) = V) (r : B →+* K)
    (r_ker : ∀ b : B, r b = 0 ↔ B.valuation (b : M) < 1)
    (r_L : ∀ a : L, ∃ h : algebraMap F M (algebraMap L F a) ∈ B, r ⟨_, h⟩ = algebraMap L K a)
    (hint : ∀ a : A, algebraMap A F a ∈ V ↔ a ∈ O)
    (hk : ∀ c : k, algebraMap A F (algebraMap k A c) = algebraMap L F (algebraMap k L c))
    (hres : ∀ u : A, u ∈ O → ∃ c : k, O.valuation (u - algebraMap k A c) < 1)
    (hli : ∀ (n : ℕ) (b : Fin n → L), LinearIndependent k b →
      LinearIndependent A (fun i => algebraMap L F (b i)))
    (hgen : IntermediateField.adjoin A (Set.range (algebraMap L F)) = ⊤)
    (si : A ≃+* A) (hsi : ∀ b : A, si b ∈ O ↔ b ∈ O) (ta : M ≃+* M)
    (hta : ∀ b : A, ta (algebraMap F M (algebraMap A F b)) = algebraMap F M (algebraMap A F (si b)))
    (hL : ∀ a : L, ∃ a' : L, ta (algebraMap F M (algebraMap L F a)) = algebraMap F M (algebraMap L F a'))
    (x : F) : ta (algebraMap F M x) ∈ B ↔ x ∈ V := by
  obtain ⟨p, q, ⟨n, c, b, hb, rfl⟩, ⟨n', d, e, he, rfl⟩, hq0, rfl⟩ := exists_eq_div_hasIndependentSumRep hk hgen x
  obtain ⟨b', hb', hpt⟩ := independent_sum_transport hk hli si ta hta hL c b hb
  obtain ⟨e', he', hqt⟩ := independent_sum_transport hk hli si ta hta hL d e he
  have hmemB : ∀ y : F, algebraMap F M y ∈ B ↔ y ∈ V := by
    intro y; rw [← hcomap]; rfl
  rw [map_div₀, map_div₀, hpt, hqt, ← map_div₀, hmemB]
  by_cases hp0 : ∑ i, algebraMap A F (c i) * algebraMap L F (b i) = 0
  · have hp0' : ∑ i, algebraMap A F (si (c i)) * algebraMap L F (b' i) = 0 := by
      apply (algebraMap F M).injective
      rw [← hpt, hp0, map_zero, map_zero]
    rw [hp0, hp0', zero_div, zero_div]
  · obtain ⟨a, -, ⟨u, hu, hu0, hui, hpu⟩, ⟨u', hu', hu0', hui', hpu'⟩⟩ :=
      independent_sum_valuation_class O V B hcomap r r_ker r_L hint hk hres si hsi c b hb b' hb' hp0
    obtain ⟨a2, ha20, ⟨w, hw, hw0, hwi, hqw⟩, ⟨w', hw', hw0', hwi', hqw'⟩⟩ :=
      independent_sum_valuation_class O V B hcomap r r_ker r_L hint hk hres si hsi d e he e' he' hq0
    rw [hpu, hpu', hqw, hqw',
      mul_unit_div_mul_unit_mem_iff O V hint _ _ _ _ hu' hw' hui' hwi' hu0' hw0' ((map_ne_zero si).2 ha20),
      mul_unit_div_mul_unit_mem_iff O V hint _ _ _ _ hu hw hui hwi hu0 hw0 ha20, ← map_div₀, hsi]

end G
end PadicSections
