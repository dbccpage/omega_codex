import Mathlib
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs.WeissauerExtension
open Polynomial

theorem exists_galois_moving_of_not_purelyInseparable (N M E : Type) [Field N] [Field M] [Field E] [Algebra N M] [Algebra M E] [Algebra N E] [IsScalarTower N M E]
    [Normal N E] [FiniteDimensional N M] (h : ¬ IsPurelyInseparable N M) :
    ∃ (σ : Gal(E/N)) (x : M), σ (algebraMap M E x) ≠ algebraMap M E x := by
  classical
  rw [isPurelyInseparable_iff] at h
  push Not at h
  obtain ⟨x, hx⟩ := h
  obtain ⟨s, n⟩ := hx (IsIntegral.of_finite N x)
  have e : minpoly N (algebraMap M E x) = minpoly N x := minpoly.algebraMap_eq (algebraMap M E).injective x
  have sp := Normal.splits (inferInstance : Normal N E) (algebraMap M E x)
  rw [e] at sp
  have c := card_rootSet_eq_natDegree s sp
  have two := (minpoly.two_le_natDegree_iff (IsIntegral.of_finite N x)).2 n
  obtain ⟨a, b, ab⟩ := Fintype.exists_pair_of_one_lt_card (α := (minpoly N x).rootSet E) (by omega)
  have r : ∀ y : (minpoly N x).rootSet E, ∃ σ : Gal(E/N), σ (algebraMap M E x) = y := fun y =>
    minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic _) (by rw [e]; exact aeval_eq_zero_of_mem_rootSet y.2)
  obtain ⟨σ, hσ⟩ := r a
  obtain ⟨τ, hτ⟩ := r b
  by_contra q
  push Not at q
  exact ab (Subtype.ext ((hσ.symm.trans (q σ x)).trans ((q τ x).symm.trans hτ)))

theorem exists_normal_moving_determined_by_finset (K N M E : Type) [Field K] [Field N] [Field M] [Field E] [Algebra K N] [Algebra N M] [Algebra M E] [Algebra N E]
    [Algebra K E] [IsScalarTower N M E] [IsScalarTower K N E] [Normal K N] [Normal K E] [FiniteDimensional N M]
    (h : ¬ IsPurelyInseparable N M) : ∃ (B : Subgroup Gal(E/K)) (S : Finset E), B.Normal ∧
      (∃ b ∈ B, ∃ x ∈ Set.range (algebraMap M E), b • x ≠ x) ∧ (∀ y ∈ S, y ∈ Set.range (algebraMap M E)) ∧
      ∀ b ∈ B, (∀ y ∈ S, b • y = y) → ∀ x ∈ Set.range (algebraMap M E), b • x = x := by
  classical
  have : Normal N E := Normal.tower_top_of_normal K N E
  have mem : ∀ b : Gal(E/K), b ∈ (AlgEquiv.restrictNormalHom N : Gal(E/K) →* Gal(N/K)).ker ↔
      ∀ n, b (algebraMap N E n) = algebraMap N E n := fun b => by
    rw [MonoidHom.mem_ker, AlgEquiv.ext_iff]
    refine forall_congr' fun n => ?_
    rw [← b.restrictNormal_commutes N n, (algebraMap N E).injective.eq_iff]
    rfl
  obtain ⟨σ, x, hx⟩ := exists_galois_moving_of_not_purelyInseparable N M E h
  let e := Module.finBasis N M
  refine ⟨_, Finset.univ.image fun i => algebraMap M E (e i), inferInstance,
    ⟨σ.restrictScalars K, (mem _).2 σ.commutes, _, ⟨x, rfl⟩, hx⟩, fun y hy => ?_, fun b hb hS => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨_, rfl⟩
  · rintro _ ⟨y, rfl⟩
    change b _ = _
    rw [← e.sum_repr y, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_mul, ← IsScalarTower.algebraMap_apply, (mem b).1 hb]
    exact congrArg _ (hS _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

theorem normal_algebraicClosure_of_finite_over_normal (K N M : Type) [Field K] [Field N] [Field M] [Algebra K N] [Algebra N M] [Algebra K M] [IsScalarTower K N M]
    [Normal K N] [FiniteDimensional N M] : Normal K (AlgebraicClosure M) := by
  have : Algebra.IsAlgebraic K M := Algebra.IsAlgebraic.trans K N M
  have : IsAlgClosure K (AlgebraicClosure M) := ⟨inferInstance, Algebra.IsAlgebraic.trans K M _⟩
  infer_instance

end HilbertianFields.HilbertianProofs.WeissauerExtension
