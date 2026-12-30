import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.UnitEmbeddingProducts.NormalClosure

namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.UnitEmbeddingProducts
open NumberField

variable {k : Type} [Field k] [NumberField k]

theorem prod_all (x : k) : ∏ τ : k →+* ℂ, τ x = algebraMap ℚ ℂ (Algebra.norm ℚ x) := by
  rw [Algebra.norm_eq_prod_embeddings ℚ ℂ x]
  exact Fintype.prod_equiv (RingHom.equivRatAlgHom k ℂ) _ _ (fun _ => rfl)

theorem norm_unit_sq_eq_one_complex (ε : (𝓞 k)ˣ) :
    (algebraMap ℚ ℂ (Algebra.norm ℚ ((ε : 𝓞 k) : k))) ^ 2 = 1 := by
  have h : |Algebra.norm ℚ ((ε : 𝓞 k) : k)| = 1 := NumberField.Units.norm k ε
  rw [← map_pow, ← sq_abs, h, one_pow, map_one]

theorem exists_all_embeddings_prod_unit_sq_eq_one (e : ℕ) (he : e = Module.finrank ℚ k) :
    ∃ Φ : Fin e → (k →+* ℂ), ∀ ε : (𝓞 k)ˣ, (∏ s, Φ s ((ε : 𝓞 k) : k)) ^ 2 = 1 := by
  have hc : Fintype.card (k →+* ℂ) = e := by
    rw [he]
    exact NumberField.Embeddings.card k ℂ
  refine ⟨fun s => (Fintype.equivFinOfCardEq hc).symm s, fun ε => ?_⟩
  rw [Equiv.prod_comp (Fintype.equivFinOfCardEq hc).symm (fun τ => τ ((ε : 𝓞 k) : k)),
    prod_all]
  exact norm_unit_sq_eq_one_complex ε

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.UnitEmbeddingProducts
