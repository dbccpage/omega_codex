import Gln.AnabelianGeometry.Foundations.ModuliSpaces.AdditionalMarkings.ValuesUnderExtension

namespace PadicSections
namespace G
namespace AdditionalMarkingTuples
open B HR LabelledCurveModuli
noncomputable section

theorem finrank_adjoin_eq_natDegree_minpoly {k F : Type} [Field k] [Field F] [Algebra k F] (x h : F)
    (hx : IntermediateField.adjoin k {x, h} = ⊤) (hi : IsIntegral (IntermediateField.adjoin k {x}) h) :
    Module.finrank (IntermediateField.adjoin k {x}) F = (minpoly (IntermediateField.adjoin k {x}) h).natDegree := by
  have htop : IntermediateField.adjoin (IntermediateField.adjoin k {x}) {h} = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, Set.singleton_union, hx]
  rw [← IntermediateField.adjoin.finrank hi, htop, IntermediateField.finrank_top']

theorem exists_monic_natDegree_eq_aeval_eq_zero {k F : Type} [Field k] [Field F] [Algebra k F] {d e : ℕ} (x h : F) (y : Fin d → Fin d → k)
    (hy : ∀ i j : Fin d, e ≤ j → y i j = 0) (he : h ^ e = ∑ i : Fin d, ∑ j : Fin d, y i j • (x ^ (i : ℕ) * h ^ (j : ℕ))) :
    ∃ q : Polynomial (IntermediateField.adjoin k {x}), q.Monic ∧ q.natDegree = e ∧ Polynomial.aeval h q = 0 := by
  let x0 : IntermediateField.adjoin k {x} := ⟨x, IntermediateField.subset_adjoin k {x} (Set.mem_singleton x)⟩
  let r : Polynomial (IntermediateField.adjoin k {x}) :=
    ∑ i : Fin d, ∑ j : Fin d, Polynomial.C (y i j • x0 ^ (i : ℕ)) * Polynomial.X ^ (j : ℕ)
  have hr : r.degree < e := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    simp only [r, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hmj
    · rw [hy i j (by omega), zero_smul]
    · rfl
  refine ⟨Polynomial.X ^ e - r, Polynomial.monic_X_pow_sub hr, ?_, ?_⟩
  · apply Polynomial.natDegree_eq_of_degree_eq_some
    rw [Polynomial.degree_sub_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]), Polynomial.degree_X_pow]
  · simp only [r, map_sub, map_sum, map_mul, Polynomial.aeval_X_pow, Polynomial.aeval_C]
    rw [he, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_mul_assoc]
    rfl

theorem finrank_adjoin_algebraMap_le_natDegree_minpoly {k k' F1 F : Type} [Field k] [Field k'] [Field F1] [Field F]
    [Algebra k k'] [Algebra k F1] [Algebra k' F] [Algebra F1 F] [Algebra k F]
    [IsScalarTower k k' F] [IsScalarTower k F1 F] (f h : F1)
    (hi : IsIntegral (IntermediateField.adjoin k {f}) h)
    (htop' : IntermediateField.adjoin k' {algebraMap F1 F f, algebraMap F1 F h} = ⊤) :
    Module.finrank (IntermediateField.adjoin k' {algebraMap F1 F f}) F ≤
      (minpoly (IntermediateField.adjoin k {f}) h).natDegree := by
  set K0 := IntermediateField.adjoin k {f}
  set K' := IntermediateField.adjoin k' {algebraMap F1 F f}
  have hle : K0.map (IsScalarTower.toAlgHom k F1 F) ≤ K'.restrictScalars k := by
    rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    simp only [Set.image_singleton, Set.singleton_subset_iff]
    exact IntermediateField.subset_adjoin k' _ (Set.mem_singleton _)
  have hmem : ∀ z : K0, ((algebraMap F1 F).comp (algebraMap K0 F1)) z ∈ K' := fun z => hle ⟨z, z.2, rfl⟩
  let φ : K0 →+* K' := ((algebraMap F1 F).comp (algebraMap K0 F1)).codRestrict K' hmem
  have hφ : (algebraMap K' F).comp φ = (algebraMap F1 F).comp (algebraMap K0 F1) := by ext z; rfl
  have hp : Polynomial.aeval (algebraMap F1 F h) ((minpoly K0 h).map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφ, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
      minpoly.aeval, map_zero]
  have hmo : ((minpoly K0 h).map φ).Monic := (minpoly.monic hi).map φ
  have hi' : IsIntegral K' (algebraMap F1 F h) := ⟨_, hmo, hp⟩
  rw [finrank_adjoin_eq_natDegree_minpoly _ _ htop' hi']
  have h1 := minpoly.min K' (algebraMap F1 F h) hmo hp
  rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hi'), Polynomial.degree_eq_natDegree hmo.ne_zero,
    Nat.cast_le] at h1
  rwa [Polynomial.natDegree_map_eq_of_injective φ.injective] at h1

end
end AdditionalMarkingTuples
end G
end PadicSections
