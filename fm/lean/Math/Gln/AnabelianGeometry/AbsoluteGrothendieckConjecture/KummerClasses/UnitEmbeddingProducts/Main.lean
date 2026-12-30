import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.UnitEmbeddingProducts.CMField

namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.UnitEmbeddingProducts
open NumberField

theorem unitEmbeddingProductTorsion_holds : UnitEmbeddingProductTorsion := by
  intro k _ _ e he
  rcases he with he | ⟨F, hF, he⟩
  · have hpos : 0 < e := he ▸ Module.finrank_pos
    refine ⟨hpos, ↥(complexNormalClosure k), inferInstance, inferInstance, ?_⟩
    obtain ⟨Φ, hΦ⟩ := exists_all_embeddings_prod_unit_sq_eq_one e he
    exact ⟨fun s => embeddingToNormalClosure (Φ s), 2, two_pos, fun ε => prod_embeddingToNormalClosure_pow_eq_one Φ 2 _ (hΦ ε)⟩
  · have h0 : 0 < Module.finrank ℚ k := Module.finrank_pos
    have hpos : 0 < e := by omega
    refine ⟨hpos, ↥(complexNormalClosure k), inferInstance, inferInstance, ?_⟩
    obtain ⟨Φ, hΦ⟩ := exists_half_embeddings_prod_unit_pow_eq_one F e he
    exact ⟨fun s => embeddingToNormalClosure (Φ s), 4 * Units.torsionOrder F,
      Nat.mul_pos (by norm_num) (Units.torsionOrder_pos F), fun ε => prod_embeddingToNormalClosure_pow_eq_one Φ _ _ (hΦ ε)⟩

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.UnitEmbeddingProducts
