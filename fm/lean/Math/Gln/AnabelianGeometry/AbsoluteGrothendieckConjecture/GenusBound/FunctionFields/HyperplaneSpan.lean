import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.FunctionFields.HyperplaneSpan.GeneralHyperplane

namespace AbsoluteGrothendieck.W83.GenusFunctionFields
open AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.FunctionFieldLemmas AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Module

theorem general_hyperplane_section_spans (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M]
    [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] :
    HyperplanePointsSpan k M := by
  intro Ω _ _ _ _ n g θ hθ hg0
  classical
  obtain ⟨m, f, hf, hg, hf', hmW⟩ : ∃ (m : ℕ) (f : Fin m → M), LinearIndependent k f ∧
      (∀ j, g j ∈ Submodule.span k (Set.range f)) ∧ (∀ i, f i ∈ Submodule.span k (Set.range g)) ∧
      m = finrank k (Submodule.span k (Set.range g)) := by
    let W := Submodule.span k (Set.range g)
    have : Module.Finite k W := FiniteDimensional.span_of_finite k (Set.finite_range g)
    let bs := Module.finBasis k W
    refine ⟨finrank k W, fun i => (bs i : M), bs.linearIndependent.map' W.subtype W.ker_subtype,
      fun j => ?_, fun i => (bs i).2, rfl⟩
    let x : W := ⟨g j, Submodule.subset_span ⟨j, rfl⟩⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun i => bs.repr x i, ?_⟩
    have := congrArg Subtype.val (bs.sum_repr x)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
    exact this
  choose a ha using fun j => (Submodule.mem_span_range_iff_exists_fun k).1 (hg j)
  choose b hb using fun i => (Submodule.mem_span_range_iff_exists_fun k).1 (hf' i)
  have hBA : ∀ l i, ∑ j, b l j * a j i = if i = l then 1 else 0 := by
    intro l
    have e1 : ∑ i, (∑ j, b l j * a j i) • f i = f l := by
      calc _ = ∑ i, ∑ j, b l j • a j i • f i := by simp_rw [Finset.sum_smul, mul_smul]
        _ = ∑ j, b l j • ∑ i, a j i • f i := by rw [Finset.sum_comm]; simp_rw [Finset.smul_sum]
        _ = f l := by simp_rw [ha]; exact hb l
    have e2 : ∑ i, (if i = l then (1 : k) else 0) • f i = f l := by simp
    have h := Fintype.linearIndependent_iff.1 hf
      (fun i => (∑ j, b l j * a j i) - if i = l then 1 else 0) (by
        simp_rw [sub_smul, Finset.sum_sub_distrib, e1, e2, sub_self])
    intro i
    exact sub_eq_zero.1 (h i)
  have hθ' := subst_indep θ hθ a b hBA
  set θ' : Fin m → Ω := fun i => ∑ j, algebraMap k Ω (a j i) * θ j with hθ'def
  let A : (Fin m → Ω) →ₗ[Ω] (Fin n → Ω) :=
    { toFun := fun u j => ∑ i, algebraMap k Ω (a j i) * u i
      map_add' := fun x y => by funext j; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        funext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring) }
  have hA : ∀ u j, A u j = ∑ i, algebraMap k Ω (a j i) * u i := fun _ _ => rfl
  have hAφ : ∀ φ : M →ₐ[k] Ω, A (fun i => φ (f i)) = fun j => φ (g j) := by
    intro φ; funext j
    rw [hA, ← ha j, map_sum]
    simp only [Algebra.smul_def, map_mul, AlgHom.commutes]
  have hθA : ∀ u, ∑ i, θ' i * u i = ∑ j, θ j * A u j := by
    intro u
    simp only [hθ'def, hA, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hZs : ∀ φ : M →ₐ[k] Ω, φ ∈ HyperplanePointSet k g θ ↔ ∑ i, θ' i * φ (f i) = 0 := fun φ => by
    show ∑ j, θ j * φ (g j) = 0 ↔ _
    rw [hθA, hAφ]
  set U : Set (Fin m → Ω) := {u | ∃ φ ∈ HyperplanePointSet k g θ, u = fun i => φ (f i)} with hUdef
  have hT : {v : Fin n → Ω | ∃ φ ∈ HyperplanePointSet k g θ, v = fun j => φ (g j)} = A '' U := by
    ext v
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      exact ⟨_, ⟨φ, hφ, rfl⟩, hAφ φ⟩
    · rintro ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
      exact ⟨φ, hφ, hAφ φ⟩
  rw [hT, Submodule.span_image]
  obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hg0
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      exact absurd (by rw [← ha j0]; simp) hj0
    · exact h
  refine ⟨?_, ?_⟩
  · have h1 := Submodule.finrank_map_le A (Submodule.span Ω U)
    have h2 := finrank_span_add_one_le_of_hyperplane U θ' ⟨0, hm⟩ (hθ'.ne_zero _) (fun u hu => by
      obtain ⟨φ, hφ, rfl⟩ := hu
      exact (hZs φ).mp hφ)
    omega
  · intro v hv hθv
    let u : Fin m → Ω := fun l => ∑ j, algebraMap k Ω (b l j) * v j
    have hAu : A u = v := by
      funext j
      have hrel : ∑ l, ((∑ i, a j i * b i l) - if l = j then 1 else 0) • g l = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
          Finset.mem_univ, if_true, Finset.sum_smul, mul_smul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.smul_sum, hb, ha, sub_self]
      have h1 := hv _ hrel
      simp only [map_sub, map_sum, map_mul, sub_mul, Finset.sum_sub_distrib, apply_ite (algebraMap k Ω),
        map_one, map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
      rw [hA]
      simp only [u, Finset.mul_sum]
      rw [Finset.sum_comm, ← sub_eq_zero, ← h1]
      congr 1
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
    have hθu : ∑ i, θ' i * u i = 0 := by rw [hθA, hAu]; exact hθv
    have hu := hyperplane_points_span_of_linearIndependent k M f θ' hf hθ' u hθu
    have hsub : Submodule.span Ω {v : Fin m → Ω | ∃ φ : M →ₐ[k] Ω, ∑ i, θ' i * φ (f i) = 0 ∧
        v = fun i => φ (f i)} ≤ Submodule.span Ω U := by
      refine Submodule.span_mono ?_
      rintro _ ⟨φ, hφ, rfl⟩
      exact ⟨φ, (hZs φ).mpr hφ, rfl⟩
    rw [← hAu]
    exact Submodule.mem_map_of_mem (hsub hu)

end AbsoluteGrothendieck.W83.GenusFunctionFields
