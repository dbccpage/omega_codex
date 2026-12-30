import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.RootsOfUnity

namespace PadicSections
namespace G

section
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem isSeparable_of_mem_constSet {x : AlgebraicClosure K} (hx : x ∈ constSet ka (AlgebraicClosure K)) :
    IsSeparable K x := by
  obtain ⟨n, hn, hxn⟩ := hx
  have : CharP K (ringChar ka) := charP_of_injective_algebraMap (algebraMap ka K).injective _
  have := Fintype.ofFinite ka
  obtain ⟨r, hp, hq⟩ := FiniteField.card ka (ringChar ka)
  have hdvd : ringChar ka ∣ Nat.card ka ^ n := by
    rw [Nat.card_eq_fintype_card, hq]
    exact dvd_pow (dvd_pow_self _ r.ne_zero) (by omega)
  have hsep := _root_.galois_poly_separable (K := K) (ringChar ka) (Nat.card ka ^ n) hdvd
  refine hsep.of_dvd (minpoly.dvd K x ?_)
  simp only [map_sub, map_pow, Polynomial.aeval_X, hxn, sub_self]

theorem isSeparable_constantExtension : Algebra.IsSeparable K (ConstantFieldCompositum₃ ka K) :=
  (IntermediateField.isSeparable_adjoin_iff_isSeparable K _).2 fun _ hx => isSeparable_of_mem_constSet hx

theorem normal_constantExtension : Normal K (ConstantFieldCompositum₃ ka K) := by
  rw [IntermediateField.normal_iff_forall_map_le']
  intro σ
  rw [ConstantFieldCompositum₃, IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
  rintro _ ⟨x, ⟨n, hn, hxn⟩, rfl⟩
  exact IntermediateField.subset_adjoin K _ ⟨n, hn, by rw [← map_pow, hxn]⟩

theorem algEquiv_mem_constantExtension (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) {x : AlgebraicClosure K}
    (hx : x ∈ ConstantFieldCompositum₃ ka K) : σ x ∈ ConstantFieldCompositum₃ ka K :=
  (IntermediateField.normal_iff_forall_map_le'.1 (normal_constantExtension (ka := ka)) σ) ⟨x, hx, rfl⟩

theorem apply_mem_proL_of_mem_galois_prime_pow (l : ℕ) (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (E : IntermediateField (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K))
    (hE : FiniteDimensional (ConstantFieldCompositum₃ ka K) E ∧ IsGalois (ConstantFieldCompositum₃ ka K) E ∧
      ∃ a : ℕ, Module.finrank (ConstantFieldCompositum₃ ka K) E = l ^ a)
    {x : AlgebraicClosure K} (hx : x ∈ E) : σ x ∈ proL ka K l := by
  obtain ⟨hfin, hgal, a, ha⟩ := hE
  let E1 : IntermediateField K (AlgebraicClosure K) :=
    (E.restrictScalars K).map (σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K)
  have hKE : ConstantFieldCompositum₃ ka K ≤ E1 := by
    intro y hy
    refine ⟨σ.symm y, ?_, by simp⟩
    show σ.symm y ∈ E
    simpa using E.algebraMap_mem ⟨σ.symm y, algEquiv_mem_constantExtension σ.symm hy⟩
  let E' : IntermediateField (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K) :=
    IntermediateField.extendScalars hKE
  have memE' : ∀ y ∈ E, σ y ∈ E' := fun y hy => ⟨y, hy, rfl⟩
  have memE'' : ∀ y ∈ E', σ.symm y ∈ E := by
    rintro _ ⟨y, hy, rfl⟩
    simpa using hy
  let i : ConstantFieldCompositum₃ ka K ≃+* ConstantFieldCompositum₃ ka K :=
    { toFun := fun y => ⟨σ y, algEquiv_mem_constantExtension σ y.2⟩
      invFun := fun y => ⟨σ.symm y, algEquiv_mem_constantExtension σ.symm y.2⟩
      left_inv := fun y => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      map_mul' := fun y z => Subtype.ext (by simp)
      map_add' := fun y z => Subtype.ext (by simp) }
  let j : E ≃+* E' :=
    { toFun := fun y => ⟨σ y, memE' y y.2⟩
      invFun := fun y => ⟨σ.symm y, memE'' y y.2⟩
      left_inv := fun y => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      map_mul' := fun y z => Subtype.ext (by simp)
      map_add' := fun y z => Subtype.ext (by simp) }
  have hc : (algebraMap (ConstantFieldCompositum₃ ka K) E').comp i.toRingHom =
      j.toRingHom.comp (algebraMap (ConstantFieldCompositum₃ ka K) E) := by
    ext y
    rfl
  have hr := Algebra.finrank_eq_of_equiv_equiv i j hc
  have hg : IsGalois (ConstantFieldCompositum₃ ka K) E' := IsGalois.of_equiv_equiv (f := i) (g := j) (by ext y; rfl)
  have hfin' : FiniteDimensional (ConstantFieldCompositum₃ ka K) E' :=
    Module.finite_of_finrank_pos (by rw [← hr]; exact Module.finrank_pos)
  have hle : E' ≤ proL ka K l :=
    le_iSup (fun E : {E : IntermediateField (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K) //
      FiniteDimensional (ConstantFieldCompositum₃ ka K) E ∧ IsGalois (ConstantFieldCompositum₃ ka K) E ∧
        ∃ a : ℕ, Module.finrank (ConstantFieldCompositum₃ ka K) E = l ^ a} => E.1) ⟨E', hfin', hg, a, by rw [← hr, ha]⟩
  exact hle (memE' x hx)

theorem galois_proL_eq_adjoin_iUnion (l : ℕ) : M ka K l = IntermediateField.adjoin K
    ((ConstantFieldCompositum₃ ka K : Set (AlgebraicClosure K)) ∪
      ⋃ E : {E : IntermediateField (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K) //
        FiniteDimensional (ConstantFieldCompositum₃ ka K) E ∧ IsGalois (ConstantFieldCompositum₃ ka K) E ∧
          ∃ a : ℕ, Module.finrank (ConstantFieldCompositum₃ ka K) E = l ^ a}, (E.1 : Set (AlgebraicClosure K))) := by
  show (proL ka K l).restrictScalars K = _
  rw [proL, IntermediateField.iSup_eq_adjoin, IntermediateField.restrictScalars_adjoin]

theorem normal_proL_extension (l : ℕ) : Normal K (M ka K l) := by
  rw [IntermediateField.normal_iff_forall_map_le']
  intro σ
  conv_lhs => rw [galois_proL_eq_adjoin_iUnion]
  rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
  rintro _ ⟨x, hx, rfl⟩
  rcases hx with hx | hx
  · exact mem_proL_of_mem_constantFieldCompositum l (algEquiv_mem_constantExtension σ hx)
  · obtain ⟨E, hxE⟩ := Set.mem_iUnion.1 hx
    exact (IntermediateField.mem_restrictScalars _).2 (apply_mem_proL_of_mem_galois_prime_pow l σ E.1 E.2 hxE)

theorem isSeparable_proL_extension (l : ℕ) : Algebra.IsSeparable K (M ka K l) := by
  have := isSeparable_constantExtension (ka := ka) (K := K)
  rw [← le_separableClosure_iff K (AlgebraicClosure K), galois_proL_eq_adjoin_iUnion,
    IntermediateField.adjoin_le_iff]
  rintro x (hx | hx)
  · have h1 := Algebra.IsSeparable.isSeparable K (⟨x, hx⟩ : ConstantFieldCompositum₃ ka K)
    apply mem_separableClosure_iff.2
    unfold IsSeparable at h1 ⊢
    rw [← minpoly.algebraMap_eq (algebraMap (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K)).injective] at h1
    exact h1
  · obtain ⟨E, hxE⟩ := Set.mem_iUnion.1 hx
    have : Algebra.IsSeparable (ConstantFieldCompositum₃ ka K) E.1 := E.2.2.1.to_isSeparable
    have h1 := Algebra.IsSeparable.isSeparable (ConstantFieldCompositum₃ ka K) (⟨x, hxE⟩ : E.1)
    have h2 : IsSeparable (ConstantFieldCompositum₃ ka K) x := by
      unfold IsSeparable at h1 ⊢
      rw [← minpoly.algebraMap_eq (algebraMap E.1 (AlgebraicClosure K)).injective] at h1
      exact h1
    apply mem_separableClosure_iff.2
    exact IsSeparable.of_algebra_isSeparable_of_isSeparable K h2

end

theorem ksGalois : MaxProLIsGalois := by
  intro l ka K _ _ _ _
  have := isSeparable_proL_extension (ka := ka) (K := K) l
  have := normal_proL_extension (ka := ka) (K := K) l
  exact isGalois_iff.2 ⟨inferInstance, inferInstance⟩

end G
end PadicSections
