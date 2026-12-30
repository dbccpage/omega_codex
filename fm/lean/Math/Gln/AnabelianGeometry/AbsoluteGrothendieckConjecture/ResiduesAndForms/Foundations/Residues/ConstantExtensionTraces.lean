import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtensionResidues

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section ConstExt

variable {k k' : Type*} [Field k] [Field k'] [CharZero k] [CharZero k'] [Algebra k k']
  [IsAlgClosed k]
  {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F]
  {F' : Type*} [Field F'] [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F']
  [Algebra k' F'] [IsScalarTower k' (RatFunc k') F']

theorem repr_iota {ι : F →+* F'} (hι : IsConstExt k k' ι) {n : ℕ}
    (b : Module.Basis (Fin n) (RatFunc k) F) (b' : Module.Basis (Fin n) (RatFunc k') F')
    (hb : ∀ i, b' i = ι (b i)) (z : F) (i : Fin n) :
    b'.repr (ι z) i = constExt k k' (b.repr z i) := by
  have hz : ι z = ∑ j, constExt k k' (b.repr z j) • b' j := by
    conv_lhs => rw [← b.sum_repr z]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hι.base, hb]
  rw [hz, b'.repr_sum_self]

theorem trace_of_basis {ι : F →+* F'} (hι : IsConstExt k k' ι) {n : ℕ}
    (b : Module.Basis (Fin n) (RatFunc k) F) (b' : Module.Basis (Fin n) (RatFunc k') F')
    (hb : ∀ i, b' i = ι (b i)) (y : F) :
    Algebra.trace (RatFunc k') F' (ι y) = constExt k k' (Algebra.trace (RatFunc k) F y) := by
  rw [Algebra.trace_eq_matrix_trace b', Algebra.trace_eq_matrix_trace b, Matrix.trace,
    Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
  rw [hb, ← map_mul, repr_iota hι b b' hb]

theorem algebraMap_ratFunc_polynomial_C (c : k') :
    algebraMap k'[X] (RatFunc k') (Polynomial.C c) = algebraMap k' (RatFunc k') c := by
  rw [← Polynomial.algebraMap_eq (R := k'), ← IsScalarTower.algebraMap_apply]

theorem indep_ratFunc {m : ℕ} (c : Fin m → k') (hc : LinearIndependent k c)
    (g : Fin m → RatFunc k)
    (h : ∑ j, algebraMap k' (RatFunc k') (c j) * constExt k k' (g j) = 0) : ∀ j, g j = 0 := by
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors k[X]) g
  have hD' : ∀ j, ∃ P : k[X], algebraMap k[X] (RatFunc k) P = (D : k[X]) • g j :=
    fun j => RingHom.mem_rangeS.1 (hD j)
  choose P hP using hD'
  have hD0 : (D : k[X]) ≠ 0 := nonZeroDivisors.coe_ne_zero D
  have hpoly : ∑ j, Polynomial.C (c j) * (P j).map (algebraMap k k') = 0 := by
    apply IsFractionRing.injective k'[X] (RatFunc k')
    rw [map_zero, map_sum]
    have e : ∀ j, algebraMap k'[X] (RatFunc k') (Polynomial.C (c j) * (P j).map (algebraMap k k')) =
        algebraMap k'[X] (RatFunc k') ((D : k[X]).map (algebraMap k k')) *
          (algebraMap k' (RatFunc k') (c j) * constExt k k' (g j)) := by
      intro j
      rw [map_mul, ← constExt_alg, hP j, Algebra.smul_def, map_mul, constExt_alg,
        algebraMap_ratFunc_polynomial_C]
      ring
    rw [Finset.sum_congr rfl (fun j _ => e j), ← Finset.mul_sum, h, mul_zero]
  have hcoef : ∀ j t, (P j).coeff t = 0 := by
    intro j t
    have h1 := congrArg (fun q : k'[X] => q.coeff t) hpoly
    simp only [finsetSum_coeff, coeff_C_mul, coeff_map, coeff_zero] at h1
    have h2 : ∑ j, (P j).coeff t • c j = 0 := by
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, mul_comm]
    exact Fintype.linearIndependent_iff.1 hc (fun j => (P j).coeff t) h2 j
  intro j
  have hPj : P j = 0 := Polynomial.ext fun t => by rw [hcoef j t, coeff_zero]
  have h3 := hP j
  rw [hPj, map_zero, Algebra.smul_def, eq_comm, mul_eq_zero] at h3
  rcases h3 with h3 | h3
  · exact absurd ((map_eq_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).1 h3) hD0
  · exact h3

theorem indep_over {ι : F →+* F'} (hι : IsConstExt k k' ι)
    (hbasis : ∃ (n : ℕ) (b : Module.Basis (Fin n) (RatFunc k) F)
      (b' : Module.Basis (Fin n) (RatFunc k') F'), ∀ i, b' i = ι (b i))
    (m : ℕ) (c : Fin m → k') (f : Fin m → F) (hc : LinearIndependent k c)
    (h : ∑ j, algebraMap k' F' (c j) * ι (f j) = 0) : ∀ j, f j = 0 := by
  obtain ⟨n, b, b', hb⟩ := hbasis
  have e1 : ∀ j, algebraMap k' F' (c j) * ι (f j) =
      algebraMap k' (RatFunc k') (c j) • ι (f j) := fun j => by
    rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  have hcoord : ∀ i j, b.repr (f j) i = 0 := by
    intro i
    apply indep_ratFunc c hc
    have h1 := congrArg (fun z => b'.repr z i) h
    simp only [Finset.sum_congr rfl (fun j _ => e1 j), map_sum, map_smul, map_zero,
      Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.coe_zero, Pi.zero_apply] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [repr_iota hι b b' hb]
  intro j
  rw [b.ext_elem_iff]
  intro i
  rw [hcoord i j, map_zero, Finsupp.zero_apply]

theorem polynomial_mul_mem_span_range_of_isConstExt {ι : F →+* F'} (hι : IsConstExt k k' ι) (P : k'[X]) :
    ∀ w : F, algebraMap (RatFunc k') F' (algebraMap k'[X] (RatFunc k') P) * ι w ∈
      Submodule.span k' (Set.range ι) := by
  induction P using Polynomial.induction_on with
  | C c =>
    intro w
    rw [algebraMap_ratFunc_polynomial_C, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)
  | add p q hp hq =>
    intro w
    rw [map_add, map_add, add_mul]
    exact add_mem (hp w) (hq w)
  | monomial n c ih =>
    intro w
    have e : algebraMap (RatFunc k') F' (algebraMap k'[X] (RatFunc k') (Polynomial.C c * X ^ (n + 1))) *
        ι w = algebraMap (RatFunc k') F' (algebraMap k'[X] (RatFunc k') (Polynomial.C c * X ^ n)) *
        ι (algebraMap (RatFunc k) F RatFunc.X * w) := by
      rw [ι.map_mul, map_ratFunc_X_of_isConstExt hι, pow_succ, ← mul_assoc,
        (algebraMap k'[X] (RatFunc k')).map_mul (Polynomial.C c * X ^ n) X,
        (algebraMap (RatFunc k') F').map_mul, RatFunc.algebraMap_X]
      ring
    rw [e]
    exact ih _

theorem exists_mul_eq_mem_span_range_of_isConstExt {ι : F →+* F'} (hι : IsConstExt k k' ι)
    (hbasis : ∃ (n : ℕ) (b : Module.Basis (Fin n) (RatFunc k) F)
      (b' : Module.Basis (Fin n) (RatFunc k') F'), ∀ i, b' i = ι (b i))
    (z : F') : ∃ a ∈ Submodule.span k' (Set.range ι), ∃ d ∈ Submodule.span k' (Set.range ι),
      d ≠ 0 ∧ z * d = a := by
  obtain ⟨n, b, b', hb⟩ := hbasis
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors k'[X])
    (fun i => b'.repr z i)
  have hD' : ∀ i, ∃ P : k'[X], algebraMap k'[X] (RatFunc k') P = (D : k'[X]) • b'.repr z i :=
    fun i => RingHom.mem_rangeS.1 (hD i)
  choose P hP using hD'
  have hD0 : (D : k'[X]) ≠ 0 := nonZeroDivisors.coe_ne_zero D
  refine ⟨∑ i, algebraMap (RatFunc k') F' (algebraMap k'[X] (RatFunc k') (P i)) * ι (b i),
    Submodule.sum_mem _ fun i _ => polynomial_mul_mem_span_range_of_isConstExt hι (P i) (b i),
    algebraMap (RatFunc k') F' (algebraMap k'[X] (RatFunc k') D), ?_, ?_, ?_⟩
  · have := polynomial_mul_mem_span_range_of_isConstExt hι (D : k'[X]) 1
    rwa [map_one, mul_one] at this
  · rw [ne_eq, map_eq_zero_iff _ (algebraMap (RatFunc k') F').injective,
      map_eq_zero_iff _ (IsFractionRing.injective k'[X] (RatFunc k'))]
    exact hD0
  · conv_lhs => rw [← b'.sum_repr z]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hP i, Algebra.smul_def, ← hb, Algebra.smul_def, map_mul]
    ring

end ConstExt

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
