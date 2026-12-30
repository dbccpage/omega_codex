import Gln.ForMathlib.Derivation.Basic

open Set

theorem Subalgebra.aeval_mem {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (S : Subalgebra R A) {a : A} (mem : a ∈ S) (P : Polynomial R) : P.aeval a ∈ S :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 mem) (P.aeval_mem_adjoin_singleton R a)

section Adjoin

variable {R A B σ : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring B] {s : Set A}
  {a : A}

open Algebra.TensorProduct in
theorem Algebra.EssFiniteType.adjoin_range {R A K L : Type*} [CommRing R] [CommRing A] [CommRing K]
    [CommRing L] [Algebra R A] [Algebra R K] [Algebra R L] [Algebra K L] [IsScalarTower R K L]
    [EssFiniteType R A] (j : A →ₐ[R] L) : EssFiniteType K (adjoin K (Set.range j)) := by
  let φ := productLeftAlgHom (ofId K L) j
  have range_eq : φ.range = adjoin K (Set.range j) := by
    rw [← Algebra.map_top, ← adjoin_one_tmul_image_eq_top _ (adjoin_univ R A), AlgHom.map_adjoin]
    simp [φ, ← Set.range_comp']
  exact range_eq ▸ .of_surjective _ φ.rangeRestrict_surjective

theorem Algebra.EssFiniteType.adjoin_iUnion_image {R A K L I : Type*} [CommRing R] [CommRing A]
    [CommRing K] [CommRing L] [Algebra R A] [Algebra R K] [Algebra R L] [Algebra K L]
    [IsScalarTower R K L] [Finite I] {C : I → Subalgebra R A} (finite : ∀ i, EssFiniteType R (C i))
    (j : I → A →ₐ[R] L) : EssFiniteType K (adjoin K (⋃ i, j i '' C i)) := by
  cases nonempty_fintype I
  rw [adjoin_iUnion, ← Finset.sup_univ_eq_iSup]
  refine Finset.sup_induction (p := fun S : Subalgebra K L ↦ EssFiniteType K S) inferInstance
    (fun S _ T _ ↦ ?compositum) fun i _ ↦ ?image
  case compositum =>
    have : EssFiniteType K (TensorProduct K S T) := .comp K S _
    exact S.mulMap_range T ▸ .of_surjective _ (S.mulMap T).rangeRestrict_surjective
  case image => exact Set.image_eq_range .. ▸ adjoin_range ((j i).comp (C i).val)

theorem RingHom.apply_mem_of_mem_adjoin [SetLike σ B] [SubsemiringClass σ B] (φ : A →+* B) {S : σ}
    (ha : a ∈ Algebra.adjoin R s) (scalars : ∀ c : R, φ (algebraMap R A c) ∈ S)
    (generators : ∀ x ∈ s, φ x ∈ S) : φ a ∈ S :=
  (Subsemiring.closure_le (t := (Subsemiring.ofClass S).comap φ)).2
    (union_subset (range_subset_iff.2 scalars) generators) ha

end Adjoin

namespace Valuation

variable {R K Γ : Type*} [CommSemiring R] [CommRing K] [Algebra R K]
  [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {γ : Γ}

theorem lt_of_mem_span {s : Set K} {x : K} (hx : x ∈ Submodule.span R s) (hγ : γ ≠ 0)
    (scalars : ∀ c : R, v (algebraMap R K c) ≤ 1) (generators : ∀ y ∈ s, v y < γ) : v x < γ := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact generators y hy
  | zero => simpa using zero_lt_iff.2 hγ
  | add y z _ _ hy hz => exact v.map_add_lt hy hz
  | smul c y _ hy =>
    rw [Algebra.smul_def, v.map_mul]
    exact (mul_le_of_le_one_left' (scalars c)).trans_lt hy

theorem le_of_mem_span {s : Set K} {x : K} (hx : x ∈ Submodule.span R s)
    (scalars : ∀ c : R, v (algebraMap R K c) ≤ 1) (generators : ∀ y ∈ s, v y ≤ γ) : v x ≤ γ :=
  le_of_forall_gt fun _ lt ↦
    v.lt_of_mem_span hx lt.ne_zero scalars fun y hy ↦ (generators y hy).trans_lt lt

open Submodule in
theorem exists_forall_le_map {k V ι : Type*} [Field k] [Infinite k] [Algebra k K] [AddCommGroup V]
    [Module k V] [Finite ι] (w : ι → Valuation K Γ) [∀ i, (w i).IsTrivialOn k]
    (φ : ι → V →ₗ[k] K) (f : ι → V) : ∃ g, ∀ i, w i (φ i (f i)) ≤ w i (φ i g) := by
  let small (i : {i // w i (φ i (f i)) ≠ 0}) := (span k {a | w i a < w i (φ i (f i))}).comap (φ i)
  have proper (i) : small i ≠ ⊤ := fun top ↦ lt_irrefl _ <| (w i).lt_of_mem_span
    (top.ge (x := f i) trivial) i.2 (IsTrivialOn.valuation_algebraMap_le_one _) fun _ ↦ id
  obtain ⟨g, large⟩ := exists_forall_notMem_of_forall_ne_top small proper
  exact ⟨g, fun i ↦ le_of_not_gt fun lt ↦ large ⟨i, lt.ne_zero⟩ (subset_span lt)⟩

end Valuation
