import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.CanonicalGenerators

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

omit [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] in
theorem exists_embedding_eq_of_isAlgebraic₂ {ι : Kb k →+* Ω} (hι : IsEmbeddingOverBase k ι) {w : Ω} (hw : IsAlgebraic k w) : ∃ x : Kb k, ι x = w := by
  have hP : minpoly k w ≠ 0 := minpoly.ne_zero hw.isIntegral
  have hf : ((minpoly k w).map (algebraMap k (Kb k))) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap k _).injective).2 hP
  have he : ι.comp (algebraMap k (Kb k)) = algebraMap k Ω := RingHom.ext fun c => by
    rw [RingHom.comp_apply, hι c, Algebra.algebraMap_self, RingHom.id_apply]
  have hr : (((minpoly k w).map (algebraMap k (Kb k))).map ι).IsRoot w := by
    rw [Polynomial.map_map, he, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  obtain ⟨x, hx⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot hf hr
  exact ⟨x, hx⟩

omit [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] in
theorem isAlgebraic_embedding {ι : Kb k →+* Ω} (hι : IsEmbeddingOverBase k ι) (x : Kb k) : IsAlgebraic k (ι x) := by
  obtain ⟨P, hP, hx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := k) x
  refine ⟨P, hP, ?_⟩
  have he : ι.comp (algebraMap k (Kb k)) = algebraMap k Ω := RingHom.ext fun c => by
    rw [RingHom.comp_apply, hι c, Algebra.algebraMap_self, RingHom.id_apply]
  rw [Polynomial.aeval_def, ← he, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hx, map_zero]

omit [Algebra (RatFunc K) Ω'] [IsScalarTower K (RatFunc K) Ω'] [IsAlgClosure (RatFunc K) Ω'] in
theorem isAlgebraic_embedding_ext {ι' : Kb k →+* Ω'} (hι' : IsEmbeddingOverBase K ι') (x : Kb k) : IsAlgebraic K (ι' x) := by
  obtain ⟨P, hP, hx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := k) x
  refine ⟨P.map (algebraMap k K), (Polynomial.map_ne_zero_iff (algebraMap k K).injective).2 hP, ?_⟩
  have he : ι'.comp (algebraMap k (Kb k)) = (algebraMap K Ω').comp (algebraMap k K) := RingHom.ext fun c => by
    rw [RingHom.comp_apply, hι' c, RingHom.comp_apply]
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← he, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hx,
    map_zero]

omit [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] in
theorem embedding_mem_algebraicClosure {ι : Kb k →+* Ω} (hι : IsEmbeddingOverBase k ι) (x : Kb k) : ι x ∈ algebraicClosure k Ω :=
  mem_algebraicClosure_iff.2 (isAlgebraic_embedding hι x)

omit [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] in
theorem embedding_codRestrict_bijective {ι : Kb k →+* Ω} (hι : IsEmbeddingOverBase k ι) : Function.Bijective (ι.codRestrict (algebraicClosure k Ω) (embedding_mem_algebraicClosure hι)) := by
  refine ⟨fun x y h => ι.injective (congrArg Subtype.val h), fun c => ?_⟩
  obtain ⟨x, hx⟩ := exists_embedding_eq_of_isAlgebraic₂ hι (mem_algebraicClosure_iff.1 c.2)
  exact ⟨x, Subtype.ext hx⟩

def bcE {ι : Kb k →+* Ω} (hι : IsEmbeddingOverBase k ι) : Kb k ≃+* AA k Ω := RingEquiv.ofBijective _ (embedding_codRestrict_bijective hι)

omit [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] in
theorem algebraMap_bcE {ι : Kb k →+* Ω} (hι : IsEmbeddingOverBase k ι) (x : Kb k) : algebraMap (AA k Ω) Ω (bcE hι x) = ι x := rfl

omit [Algebra (RatFunc k) Ω] [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω] in
theorem embedding_symm_eq_algebraMap {ι : Kb k →+* Ω} (hι : IsEmbeddingOverBase k ι) (c : AA k Ω) : ι ((bcE hι).symm c) = algebraMap (AA k Ω) Ω c := by
  rw [← algebraMap_bcE hι, RingEquiv.apply_symm_apply]

end
end
end AbsoluteGrothendieck.GenusZeroProLGluing
