import Mathlib

noncomputable section

open Polynomial IntermediateField

namespace PadicSections
namespace G
namespace FrobeniusOrbitRoots

variable {F : Type} [Field F] [Fintype F]

theorem fix_iff (x : AlgebraicClosure F) (k : ℕ) :
    x ^ (Fintype.card F ^ k) = x ↔ (minpoly F x).natDegree ∣ k := by
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional F F⟮x⟯ := adjoin.finiteDimensional hx
  have : Finite F⟮x⟯ := Module.finite_of_finite F
  rw [← adjoin.finrank hx, ← FiniteField.orderOf_frobeniusAlgHom F F⟮x⟯,
    orderOf_dvd_iff_pow_eq_one]
  have hpow : ∀ y : F⟮x⟯, (FiniteField.frobeniusAlgHom F F⟮x⟯ ^ k) y = y ^ (Fintype.card F ^ k) := by
    intro y
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
  constructor
  · intro h
    apply adjoin_algHom_ext
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    rw [hpow, AlgHom.one_apply]
    exact Subtype.ext (by simpa using h)
  · intro h
    have := congrArg (fun φ : F⟮x⟯ →ₐ[F] F⟮x⟯ => ((φ (AdjoinSimple.gen F x) : F⟮x⟯) : AlgebraicClosure F)) h
    simp only [hpow, AlgHom.one_apply, AdjoinSimple.coe_gen] at this
    simpa using this

lemma pow_apply (i : ℕ) (y : AlgebraicClosure F) :
    (FiniteField.frobeniusAlgHom F (AlgebraicClosure F) ^ i) y = y ^ (Fintype.card F ^ i) := by
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

lemma pow_inj (i : ℕ) : Function.Injective fun y : AlgebraicClosure F => y ^ (Fintype.card F ^ i) := by
  intro a b h
  have := (FiniteField.frobeniusAlgHom F (AlgebraicClosure F) ^ i).toRingHom.injective
    (a₁ := a) (a₂ := b) (by
      show (FiniteField.frobeniusAlgHom F (AlgebraicClosure F) ^ i) a =
        (FiniteField.frobeniusAlgHom F (AlgebraicClosure F) ^ i) b
      rw [pow_apply, pow_apply]; exact h)
  exact this

lemma orbit_inj (x : AlgebraicClosure F) {i j : ℕ} (hi : i < (minpoly F x).natDegree)
    (hj : j < (minpoly F x).natDegree) (h : x ^ (Fintype.card F ^ i) = x ^ (Fintype.card F ^ j)) :
    i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi h.symm (by omega)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  have e : x ^ (Fintype.card F ^ (i + k)) = (x ^ (Fintype.card F ^ k)) ^ (Fintype.card F ^ i) := by
    rw [← pow_mul, ← pow_add, add_comm]
  rw [e] at h
  have h2 : x ^ (Fintype.card F ^ k) = x := (pow_inj i h).symm
  rw [fix_iff] at h2
  rcases Nat.eq_zero_or_pos k with hk | hk
  · omega
  · have := Nat.le_of_dvd hk h2; omega

lemma root_orbit (x : AlgebraicClosure F) (i : ℕ) :
    aeval (x ^ (Fintype.card F ^ i)) (minpoly F x) = 0 := by
  rw [← pow_apply, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

lemma periodic (x : AlgebraicClosure F) (k j : ℕ) :
    x ^ (Fintype.card F ^ ((minpoly F x).natDegree * k + j)) = x ^ (Fintype.card F ^ j) := by
  have h : x ^ (Fintype.card F ^ ((minpoly F x).natDegree * k)) = x :=
    (fix_iff x _).mpr (dvd_mul_right _ _)
  rw [pow_add, pow_mul, h]

theorem roots_eq (x : AlgebraicClosure F) :
    ((minpoly F x).map (algebraMap F (AlgebraicClosure F))).roots =
      (Multiset.range (minpoly F x).natDegree).map fun i => x ^ (Fintype.card F ^ i) := by
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hm := minpoly.monic hx
  have hne : (minpoly F x).map (algebraMap F (AlgebraicClosure F)) ≠ 0 := (hm.map _).ne_zero
  have hnd : ((Multiset.range (minpoly F x).natDegree).map
      fun i => x ^ (Fintype.card F ^ i)).Nodup := by
    refine (Multiset.nodup_range _).map_on ?_
    intro i hi j hj h
    rw [Multiset.mem_range] at hi hj
    exact orbit_inj x hi hj h
  symm
  apply Multiset.eq_of_le_of_card_le
  · rw [Multiset.le_iff_subset hnd]
    intro y hy
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hy
    rw [mem_roots hne, IsRoot, eval_map, ← aeval_def]
    exact root_orbit x i
  · rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map, Multiset.card_map,
      Multiset.card_range]

end FrobeniusOrbitRoots
end G
end PadicSections
