import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.AffineCoordinateChange

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia Polynomial
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

section
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω]
  {K : Type} [Field K] [Algebra k K] {Ω' : Type} [Field Ω'] [Algebra K Ω'] [Algebra (RatFunc K) Ω']
  [IsScalarTower K (RatFunc K) Ω'] [IsAlgClosure (RatFunc K) Ω']
  {ι : Kb k →+* Ω} {ι' : Kb k →+* Ω'}

def bcS (u v : K) : Ω' := (tt K Ω' - algebraMap K Ω' u) * algebraMap K Ω' v

def bcC (hι : IsEmbeddingOverBase k ι) (ι' : Kb k →+* Ω') : AA k Ω →+* Ω' := ι'.comp (bcE hι).symm.toRingHom

omit [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω]
  [Algebra (RatFunc K) Ω'] [IsScalarTower K (RatFunc K) Ω'] [IsAlgClosure (RatFunc K) Ω'] in
theorem bcC_mem_algebraicClosure (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (c : AA k Ω) : bcC hι ι' c ∈ algebraicClosure K Ω' :=
  mem_algebraicClosure_iff.2 (isAlgebraic_embedding_ext hι' _)

def constantsToAlgebraicElements (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') : AA k Ω →+* AA K Ω' := (bcC hι ι').codRestrict (algebraicClosure K Ω') (bcC_mem_algebraicClosure hι hι')

omit [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] in
theorem transcendental_affine_coordinate (u : K) {v : K} (hv : v ≠ 0) : Transcendental (AA K Ω') (bcS (Ω' := Ω') u v) := by
  intro h
  apply ge_tr K Ω'
  have hi := h.isIntegral
  have hc : ∀ c : K, IsIntegral (AA K Ω') (algebraMap K Ω' c) := fun c => by
    rw [IsScalarTower.algebraMap_apply K (AA K Ω') Ω']; exact isIntegral_algebraMap
  have e : tt K Ω' = bcS u v * algebraMap K Ω' v⁻¹ + algebraMap K Ω' u := by
    rw [bcS, mul_assoc, ← map_mul, mul_inv_cancel₀ hv, map_one, mul_one, sub_add_cancel]
  rw [e]
  exact ((hi.mul (hc _)).add (hc _)).isAlgebraic

def affineSubstEval (hι : IsEmbeddingOverBase k ι) (ι' : Kb k →+* Ω') (u v : K) : (AA k Ω)[X] →+* Ω' := eval₂RingHom (bcC hι ι') (bcS u v)

omit [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] in
theorem affineSubstEval_ne_zero (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) {q : (AA k Ω)[X]} (hq : q ≠ 0) :
    affineSubstEval hι ι' u v q ≠ 0 := by
  intro h
  apply transcendental_affine_coordinate (Ω' := Ω') u hv
  refine ⟨q.map (constantsToAlgebraicElements hι hι'), (Polynomial.map_ne_zero_iff (constantsToAlgebraicElements hι hι').injective).2 hq, ?_⟩
  rw [aeval_def, eval₂_map]
  exact h

def bcψ (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) : RatFunc (AA k Ω) →+* Ω' :=
  RatFunc.liftRingHom (affineSubstEval hι ι' u v) fun p hp => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact affineSubstEval_ne_zero hι hι' u hv (nonZeroDivisors.ne_zero hp)

def closureEmbedding (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) : Ω →+* Ω' := by
  letI := (bcψ hι hι' u hv).toAlgebra
  haveI := isAlgClosed_of_isAlgClosure_ratFunc K Ω'
  haveI := IsAlgClosure.isAlgebraic (R := RatFunc (AA k Ω)) (K := Ω)
  exact (IsAlgClosed.lift (M := Ω') (R := RatFunc (AA k Ω)) (S := Ω)).toRingHom

theorem closureEmbedding_algebraMap (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) (f : RatFunc (AA k Ω)) :
    closureEmbedding hι hι' u hv (algebraMap (RatFunc (AA k Ω)) Ω f) = bcψ hι hι' u hv f := by
  letI := (bcψ hι hι' u hv).toAlgebra
  haveI := isAlgClosed_of_isAlgClosure_ratFunc K Ω'
  haveI := IsAlgClosure.isAlgebraic (R := RatFunc (AA k Ω)) (K := Ω)
  exact (IsAlgClosed.lift (M := Ω') (R := RatFunc (AA k Ω)) (S := Ω)).commutes f

theorem closureEmbedding_embedding (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) (x : Kb k) : closureEmbedding hι hι' u hv (ι x) = ι' x := by
  rw [← algebraMap_bcE hι x, IsScalarTower.algebraMap_apply (AA k Ω) (RatFunc (AA k Ω)) Ω, closureEmbedding_algebraMap,
    RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, bcψ, RatFunc.liftRingHom_algebraMap, affineSubstEval,
    coe_eval₂RingHom, eval₂_C, bcC, RingHom.comp_apply]
  simp

theorem closureEmbedding_coordinate (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) : closureEmbedding hι hι' u hv (tt k Ω) = bcS u v := by
  rw [← ge_phi_X, closureEmbedding_algebraMap, ← RatFunc.algebraMap_X, bcψ, RatFunc.liftRingHom_algebraMap, affineSubstEval,
    coe_eval₂RingHom, eval₂_X]

theorem closureEmbedding_algebraMap₂ (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) (c : k) :
    closureEmbedding hι hι' u hv (algebraMap k Ω c) = algebraMap K Ω' (algebraMap k K c) := by
  have h := hι c
  rw [Algebra.algebraMap_self, RingHom.id_apply] at h
  rw [← h, closureEmbedding_embedding, hι' c]

end
end
end AbsoluteGrothendieck.GenusZeroProLGluing
