import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtensionStatement

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section Disj

variable {k k' : Type*} [Field k] [Field k'] [CharZero k] [CharZero k'] [Algebra k k']
  [IsAlgClosed k]

theorem disj_poly (a : k'[X])
    (ha : ∀ t : k, a.eval (algebraMap k k' t) ∈ Set.range (algebraMap k k')) :
    ∃ a₀ : k[X], a₀.map (algebraMap k k') = a := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k k')
    (LinearMap.ker_eq_bot.mpr (algebraMap k k').injective)
  have hπ' : ∀ s : k, π (algebraMap k k' s) = s := fun s => LinearMap.congr_fun hπ s
  let a₀ : k[X] := ∑ n ∈ Finset.range (a.natDegree + 1), C (π (a.coeff n)) * X ^ n
  have hc : ∀ n, a₀.coeff n = π (a.coeff n) := fun n => by
    simp only [a₀, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have hdeg : a₀.natDegree ≤ a.natDegree := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [hc, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hn), map_zero]
  refine ⟨a₀, ?_⟩
  have hroot : ∀ t : k, (a - a₀.map (algebraMap k k')).IsRoot (algebraMap k k' t) := by
    intro t
    obtain ⟨s, hs⟩ := ha t
    have h1 : π (a.eval (algebraMap k k' t)) = a₀.eval t := by
      rw [eval_eq_sum_range, eval_eq_sum_range' (n := a.natDegree + 1) (by omega), map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hc, ← map_pow, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    show eval _ (a - _) = 0
    rw [eval_sub, eval_map, eval₂_at_apply, ← h1, ← hs, hπ', sub_self]
  have hinf : Set.Infinite {z : k' | IsRoot (a - a₀.map (algebraMap k k')) z} :=
    (Set.infinite_range_of_injective (algebraMap k k').injective).mono
      (by rintro _ ⟨t, rfl⟩; exact hroot t)
  exact (sub_eq_zero.mp (eq_zero_of_infinite_isRoot _ hinf)).symm

theorem disj_mem_of_integral {z : k'} (hz : IsIntegral k z) : z ∈ Set.range (algebraMap k k') :=
  minpoly.mem_range_of_degree_eq_one k z
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hz))

theorem disj_eval_mem (a : k'[X])
    (ha : ∃ Q : k[X][X], Q.Monic ∧ Q.eval₂ (mapRingHom (algebraMap k k')) a = 0) (t : k) :
    a.eval (algebraMap k k' t) ∈ Set.range (algebraMap k k') := by
  obtain ⟨Q, hQ, hQa⟩ := ha
  refine disj_mem_of_integral ⟨Q.map (evalRingHom t), hQ.map _, ?_⟩
  have hc : (evalRingHom (algebraMap k k' t)).comp (mapRingHom (algebraMap k k')) =
      (algebraMap k k').comp (evalRingHom t) := by
    ext c
    · simp
    · simp
  have := congrArg (evalRingHom (algebraMap k k' t)) hQa
  rw [hom_eval₂, hc, map_zero] at this
  rw [eval₂_map]
  simpa using this


theorem disj_constExt_div (A B : k[X]) :
    constExt k k' (algebraMap k[X] (RatFunc k) A / algebraMap k[X] (RatFunc k) B) =
      algebraMap k'[X] (RatFunc k') (A.map (algebraMap k k')) /
        algebraMap k'[X] (RatFunc k') (B.map (algebraMap k k')) := by
  rw [constExt, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div]
  rfl

theorem disj_constExt_alg (A : k[X]) :
    constExt k k' (algebraMap k[X] (RatFunc k) A) =
      algebraMap k'[X] (RatFunc k') (A.map (algebraMap k k')) := by
  have h := disj_constExt_div (k' := k') A 1
  rwa [map_one, div_one, Polynomial.map_one, map_one, div_one] at h

theorem disj_ratfunc (c : RatFunc k')
    (hc : ∃ P : (RatFunc k)[X], P.Monic ∧ P.eval₂ (constExt k k') c = 0) :
    c ∈ Set.range (constExt k k') := by
  let _ : Algebra (RatFunc k) (RatFunc k') := (constExt k k').toAlgebra
  let _ : Algebra k[X] (RatFunc k') :=
    ((algebraMap k'[X] (RatFunc k')).comp (mapRingHom (algebraMap k k'))).toAlgebra
  have _ : IsScalarTower k[X] (RatFunc k) (RatFunc k') :=
    IsScalarTower.of_algebraMap_eq fun A => (disj_constExt_alg A).symm
  have hint : IsIntegral (RatFunc k) c := by
    obtain ⟨P, hP, hPc⟩ := hc
    exact ⟨P, hP, hPc⟩
  have halg : IsAlgebraic k[X] c :=
    (IsFractionRing.isAlgebraic_iff k[X] (RatFunc k) (RatFunc k')).mpr hint.isAlgebraic
  obtain ⟨y, hy0, ⟨Q, hQ, hQc⟩⟩ := IsAlgebraic.exists_integral_multiple halg
  have hint' : IsIntegral k'[X] (y • c) := by
    refine ⟨Q.map (mapRingHom (algebraMap k k')), hQ.map _, ?_⟩
    rw [eval₂_map]
    exact hQc
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
  have haQ : Q.eval₂ (mapRingHom (algebraMap k k')) a = 0 := by
    apply IsFractionRing.injective k'[X] (RatFunc k')
    rw [hom_eval₂, map_zero, ha]
    exact hQc
  obtain ⟨a₀, rfl⟩ := disj_poly a (disj_eval_mem a ⟨Q, hQ, haQ⟩)
  refine ⟨algebraMap k[X] (RatFunc k) a₀ / algebraMap k[X] (RatFunc k) y, ?_⟩
  have hy' : algebraMap k'[X] (RatFunc k') (y.map (algebraMap k k')) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective k'[X] (RatFunc k'))]
    exact (Polynomial.map_ne_zero_iff (algebraMap k k').injective).mpr hy0
  rw [disj_constExt_div, div_eq_iff hy', ha, Algebra.smul_def, mul_comm]
  rfl

section Ext

variable {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
  [Algebra k F] [IsScalarTower k (RatFunc k) F]
  {F' : Type*} [Field F'] [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F']
  [Algebra k' F'] [IsScalarTower k' (RatFunc k') F']

theorem disj_basis {ι : F →+* F'} (hι : IsConstExt k k' ι) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) (RatFunc k) F) (b' : Module.Basis (Fin n) (RatFunc k') F'),
      ∀ i, b' i = ι (b i) := by
  let pb := Field.powerBasisOfFiniteOfSeparable (RatFunc k) F
  have hαint : IsIntegral (RatFunc k) pb.gen := IsIntegral.of_finite _ _
  have hβint : IsIntegral (RatFunc k') (ι pb.gen) := IsIntegral.of_finite _ _
  have hcomp : (algebraMap (RatFunc k') F').comp (constExt k k') =
      ι.comp (algebraMap (RatFunc k) F) := by
    ext g
    exact (hι.base g).symm
  have hroot : aeval (ι pb.gen) ((minpoly (RatFunc k) pb.gen).map (constExt k k')) = 0 := by
    rw [aeval_def, eval₂_map, hcomp, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  have hdvd := minpoly.dvd (RatFunc k') (ι pb.gen) hroot
  let _ : Algebra (RatFunc k) (RatFunc k') := (constExt k k').toAlgebra
  have hcoef : ∀ i, (minpoly (RatFunc k') (ι pb.gen)).coeff i ∈ Set.range (constExt k k') := by
    intro i
    obtain ⟨P, hP, hPc⟩ := isIntegral_coeff_of_dvd (minpoly (RatFunc k) pb.gen)
      (minpoly (RatFunc k') (ι pb.gen)) (minpoly.monic hαint) (minpoly.monic hβint) hdvd i
    exact disj_ratfunc _ ⟨P, hP, hPc⟩
  obtain ⟨g₀, hg₀map, hg₀deg, hg₀monic⟩ :=
    lifts_and_degree_eq_and_monic ((lifts_iff_coeff_lifts _).mpr hcoef) (minpoly.monic hβint)
  have hg₀α : aeval pb.gen g₀ = 0 := by
    apply ι.injective
    rw [map_zero, aeval_def, hom_eval₂, ← hcomp, ← eval₂_map, hg₀map, ← aeval_def, minpoly.aeval]
  have hle : pb.dim ≤ (minpoly (RatFunc k') (ι pb.gen)).natDegree := by
    have h1 := natDegree_le_of_dvd (minpoly.dvd _ _ hg₀α) hg₀monic.ne_zero
    rw [natDegree_eq_of_degree_eq hg₀deg, pb.natDegree_minpoly] at h1
    exact h1
  have hli : LinearIndependent (RatFunc k') (fun i : Fin pb.dim => ι pb.gen ^ (i : ℕ)) :=
    (linearIndependent_pow (K := RatFunc k') (ι pb.gen)).comp (Fin.castLE hle)
      (Fin.castLE_injective hle)
  have hcard : Fintype.card (Fin pb.dim) = Module.finrank (RatFunc k') F' := by
    rw [Fintype.card_fin, hι.deg, pb.finrank]
  refine ⟨pb.dim, pb.basis, basisOfLinearIndependentOfCardEqFinrank' _ hli hcard, fun i => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank', pb.basis_eq_pow, map_pow]

end Ext

end Disj

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
