import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.ValuesAtPlace

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
open scoped Pointwise IntermediateField
section
variable {k C Λ n A : Type} [Field k] [Field C] [Algebra k C]
theorem eq_span_range_algebraMap_coord (b : Module.Basis Λ k C) (S : Finset Λ) (g : A → n → C) (h : ∀ l ∉ S, ∀ a i, b.coord l (g a i) = 0) (J : Submodule C (n → C))
    (e : J = Submodule.span C (Set.range g)) (r : J ≤ Submodule.span C {y ∈ J | ∀ i, y i ∈ (algebraMap k C).range}) :
    J = Submodule.span C (Set.range fun (x : A × S) i => algebraMap k C (b.coord x.2 (g x.1 i))) := by
  apply le_antisymm
  · rw [e, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have : g a = ∑ l : S, b l • fun i => algebraMap k C (b.coord l (g a i)) := by
      ext i
      conv_lhs => rw [← b.linearCombination_repr (g a i), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (b.repr (g a i)) (s := S)
        (fun l m => by_contra fun o => Finsupp.mem_support_iff.1 m (h l o a i)) (fun i a => a • b i) (by simp), ← Finset.sum_coe_sort]
      simp [Algebra.smul_def, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a, l), rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨a, l⟩, rfl⟩
    have key : ∀ y ∈ Submodule.span C {y ∈ J | ∀ i, y i ∈ (algebraMap k C).range}, ∀ c : C, (fun i => algebraMap k C (b.coord l (c * y i))) ∈ J := by
      intro y m
      induction m using Submodule.span_induction with
      | mem y m =>
        intro c
        convert J.smul_mem (algebraMap k C (b.coord l c)) m.1 using 1
        ext i
        obtain ⟨z, o⟩ := m.2 i
        rw [Pi.smul_apply, ← o, mul_comm, ← Algebra.smul_def, map_smul]; simp [mul_comm]
      | zero => intro c; convert J.zero_mem using 1; ext i; simp
      | add x y _ _ u v => intro c; convert J.add_mem (u c) (v c) using 1; ext i; simp [mul_add]
      | smul d x _ u => intro c; simpa [mul_assoc] using u (c * d)
    simpa using key (g a) (r (e ▸ Submodule.subset_span ⟨a, rfl⟩)) 1
def coeffLinearMap (L : C →ₗ[k] k) (q : C[X]) : k[X] := ∑ e ∈ q.support, monomial e (L (q.coeff e))
theorem eval_coeffLinearMap (L : C →ₗ[k] k) (q : C[X]) (x : k) : (coeffLinearMap L q).eval x = L (q.eval (algebraMap k C x)) := by
  rw [coeffLinearMap, eval_finsetSum, eval_eq_sum, sum_def, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [eval_monomial, ← map_pow, mul_comm (q.coeff e), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
end
theorem coordinatesOverSmallField_of_valuesAtPlaces : ValuesAtPlaces → CoordinatesOverSmallField := by
  intro P p _ C _ _ _ _ _ hp k Ω _ _ _ _ ι t _ _ B D tr n _ d m β v
  obtain ⟨a, c, -⟩ := P p C hp k Ω ι t B D tr
  let _ := ι.toAlgebra
  have ie : algebraMap k C = ι := rfl
  let b := Module.Basis.ofVectorSpace k C
  let S := (Finset.univ : Finset (Fin m × n × Fin d)).biUnion fun x => (v x.1 x.2).support.biUnion fun e => (b.repr ((v x.1 x.2).coeff e)).support
  have hS : ∀ l ∉ S, ∀ a x, coeffLinearMap (b.coord l) (v a x) = 0 := fun l o a x => Finset.sum_eq_zero fun e m => by
    have : b.repr ((v a x).coeff e) l = 0 := by_contra fun q =>
      o (Finset.mem_biUnion.2 ⟨(a, x), Finset.mem_univ _, Finset.mem_biUnion.2 ⟨e, m, Finsupp.mem_support_iff.2 q⟩⟩)
    simp [this]
  let w := (Fintype.equivFin (Fin m × S)).symm
  refine ⟨_, fun x i => ∑ j : Fin d, β ^ (j : ℕ) * aeval t (coeffLinearMap (b.coord (w x).2) (v (w x).1 (i, j))), fun V pl tV βV => ?_⟩
  obtain ⟨φ, h⟩ := exists_readsValuesAtPlace (a V pl) (c V pl)
  refine ⟨fun x i => sum_mem fun j _ => mul_mem (pow_mem βV _) (readsValuesAtPlace_aeval h tV _).1, fun J e r => ?_⟩
  have q : ∀ l a i, b.coord l (∑ j : Fin d, vl ι β V ^ (j : ℕ) * (v a (i, j)).eval (vl ι t V)) =
      ∑ j : Fin d, φ ⟨β, βV⟩ ^ (j : ℕ) * (coeffLinearMap (b.coord l) (v a (i, j))).eval (φ ⟨t, tV⟩) := fun l a i => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_coeffLinearMap, h.1 ⟨β, βV⟩, h.1 ⟨t, tV⟩, ← map_pow, ← ie, ← Algebra.smul_def, map_smul, smul_eq_mul]
  rw [eq_span_range_algebraMap_coord b S _ (fun l o a i => by simp only [q, hS l o, eval_zero, mul_zero, Finset.sum_const_zero]) J e r, ← w.surjective.range_comp]
  congr 2
  ext x i
  simp only [Function.comp, q]
  rw [readsValuesAtPlace_sum h _ fun j _ => mul_mem (pow_mem βV _) (readsValuesAtPlace_aeval h tV _).1, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [placeValue_mul_of_readsValuesAtPlace h (pow_mem βV _) (readsValuesAtPlace_aeval h tV _).1, (readsValuesAtPlace_aeval h tV _).2, placeValue_pow_of_readsValuesAtPlace h βV, h.1 ⟨β, βV⟩, h.1 ⟨t, tV⟩, ie, map_mul, map_pow, eval_map, eval₂_hom]
end ProPGrothendieck.SurfaceActionLimitTower.A
