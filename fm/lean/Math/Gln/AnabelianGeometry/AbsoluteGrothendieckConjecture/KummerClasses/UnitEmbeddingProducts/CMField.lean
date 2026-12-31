import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.UnitEmbeddingProducts.ConjugatePairs

namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.UnitEmbeddingProducts
open NumberField ComplexEmbedding
open scoped ComplexConjugate

variable {k : Type} [Field k] [NumberField k] (F : IntermediateField ℚ k)

theorem prod_conjugatePairReps_unit_pow_eq_one [IsCMField F] (u : (𝓞 F)ˣ) :
    (∏ ψ ∈ conjugatePairReps F, ψ ((u : 𝓞 F) : F)) ^ (4 * Units.torsionOrder F) = 1 := by
  set w := Units.torsionOrder F
  set a : F := ((u : 𝓞 F) : F)
  have hpair := prod_eq_prod_involutionPairReps (fun ψ : F →+* ℂ => conjugate ψ) (conjugate_conjugate_embedding F) (conjugate_ne_self_of_isCMField F)
    (fun ψ : F →+* ℂ => ψ a)
  rw [prod_all] at hpair
  have hN := norm_unit_sq_eq_one_complex u
  have key : (∏ ψ ∈ conjugatePairReps F, ψ a) ^ (2 * w) = (algebraMap ℚ ℂ (Algebra.norm ℚ a)) ^ w := by
    rw [hpair, ← Finset.prod_pow, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun ψ _ => ?_
    rw [mul_pow, conjugate_coe_eq, conj_unit_pow_torsionOrder_eq F u ψ, ← pow_add, two_mul]
  rw [show 4 * w = 2 * w * 2 by ring, pow_mul, key, ← pow_mul, show w * 2 = 2 * w by ring,
    pow_mul, hN, one_pow]

theorem exists_half_embeddings_prod_unit_pow_eq_one [IsCMField F] (e : ℕ) (he : 2 * e = Module.finrank ℚ k) :
    ∃ Φ : Fin e → (k →+* ℂ), ∀ ε : (𝓞 k)ˣ,
      (∏ s, Φ s ((ε : 𝓞 k) : k)) ^ (4 * Units.torsionOrder F) = 1 := by
  have hc := card_embeddingsOverCMType F e he
  refine ⟨fun s => embeddingsOverToRingHom F ((Fintype.equivFinOfCardEq hc).symm s).1.1
    ((Fintype.equivFinOfCardEq hc).symm s).2, fun ε => ?_⟩
  rw [Equiv.prod_comp (Fintype.equivFinOfCardEq hc).symm
    (fun p : embeddingsOverCMType F => embeddingsOverToRingHom F p.1.1 p.2 ((ε : 𝓞 k) : k)), prod_embeddingsOverCMType_eq_prod_norm]
  exact prod_conjugatePairReps_unit_pow_eq_one F (Units.map (RingOfIntegers.norm F) ε)

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.UnitEmbeddingProducts
