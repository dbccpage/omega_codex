import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
section

open scoped TensorProduct Matrix NumberField
open Polynomial NumberField

namespace DefiniteUnitaryGroup
section
variable {E B : Type} [Field E] [DivisionRing B] [Algebra E B] [FiniteDimensional E B] {n : ℕ}
  {A : Type} [CommRing A] [Algebra E A]

theorem charpoly_mulLeft_one_tmul (b : B) : (LinearMap.mulLeft A ((1 : A) ⊗ₜ[E] b)).charpoly =
    (LinearMap.mulLeft E b).charpoly.map (algebraMap E A) :=
  charpoly_eq_map_of_semilinear_basis (Module.finBasis E B) ((Module.finBasis E B).baseChange A) (algebraMap E A)
    (TensorProduct.mk E A B 1).toAddMonoidHom (fun a m => by simp) (fun i => by simp) _ _
    fun m => by simp

variable [Algebra.IsCentral E B] [CharZero E] (hn : 0 < n) (hd : Module.finrank E B = n ^ 2)
include hn hd

theorem reducedNorm_one_tmul (b : B) : reducedNorm₂ n A ((1 : A) ⊗ₜ[E] b) = algebraMap E A (reducedNorm₂ n E b) := by
  obtain ⟨q, h⟩ := exists_isReducedCharpoly hn hd ((1 : E) ⊗ₜ[E] b)
  have h1 : IsPrd n E b q := ⟨h.1, by rw [h.2, charpoly_mulLeft_one_tmul]; simp⟩
  have h2 : IsPrd n A ((1 : A) ⊗ₜ[E] b) (q.map (algebraMap E A)) :=
    ⟨h.1.map _, by rw [← Polynomial.map_pow, h1.2, charpoly_mulLeft_one_tmul]⟩
  rw [reducedNorm_eq_neg_one_pow_mul_coeff_zero₃ (unit_n E _ hn) h1, reducedNorm_eq_neg_one_pow_mul_coeff_zero₃ (unit_n E _ hn) h2]
  simp

theorem continuous_reducedNorm [TopologicalSpace A] [IsTopologicalRing A] :
    @Continuous _ _ (moduleTopology A _) _ fun x : A ⊗[E] B => reducedNorm₂ n A x := by
  let _ : TopologicalSpace (A ⊗[E] B) := moduleTopology A _
  have : IsModuleTopology A (A ⊗[E] B) := ⟨rfl⟩
  let e := Module.finBasis E B
  let R := MvPolynomial (Fin (Module.finrank E B)) E
  let X : R ⊗[E] B := ∑ i, MvPolynomial.X i ⊗ₜ e i
  have h : (fun x : A ⊗[E] B => reducedNorm₂ n A x) = fun x => MvPolynomial.eval ((e.baseChange A).equivFun x)
      (MvPolynomial.map (algebraMap E A) (reducedNorm₂ n R X)) := by
    ext x
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, ← reducedNorm_map hn hd]
    congr 1
    conv_lhs => rw [← (e.baseChange A).sum_repr x]
    simp [X, R, TensorProduct.smul_tmul']
  rw [h]
  exact (MvPolynomial.continuous_eval _).comp
    (IsModuleTopology.continuous_of_linearMap (e.baseChange A).equivFun.toLinearMap)

omit [CharZero E] in
theorem complex_splitting_of_matrix_embedding (φ : E →+* ℂ) (ψ : B →+* Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ a, ψ (algebraMap E B a) = Matrix.scalar _ (φ a)) : letI := φ.toAlgebra
    ∃ Ψ : ℂ ⊗[E] B ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ, ∀ z b, Ψ (z ⊗ₜ b) = z • ψ b := by
  let _ := φ.toAlgebra
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := isSimpleRing_baseChange (E := E) (B := B) ℂ
  let ψ' : B →ₐ[E] Matrix (Fin n) (Fin n) ℂ := { ψ with commutes' := h }
  let Ψ : ℂ ⊗[E] B →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) ψ' fun a b => Algebra.commutes a _
  have hi : Function.Injective Ψ := Ψ.toRingHom.injective
  have hs : Function.Surjective Ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Ψ.toLinearMap) (by
      simp [hd, Module.finrank_matrix, sq])).1 hi
  exact ⟨AlgEquiv.ofBijective Ψ ⟨hi, hs⟩, fun z b => by
    rw [Algebra.smul_def]; rfl⟩

end

section
variable {E B : Type} [Field E] [NumberField E] [IsCMField E] [DivisionRing B] [Algebra E B]
  [StarRing B] [StarModule E B] [FiniteDimensional E B] {n : ℕ} {A : Type} [CommRing A] [Algebra E A]

omit [FiniteDimensional E B] in
theorem dagger_smul (c : Conj E A) (a : A) (m : A ⊗[E] B) : dag B c (a • m) = c.c a • dag B c m := by
  induction m with
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul l b => simp [TensorProduct.smul_tmul', dagger_tmul₂]

theorem charpoly_mulLeft_dagger (c : Conj E A) (x : A ⊗[E] B) : (LinearMap.mulLeft A (dag B c x)).charpoly =
    (LinearMap.mulRight A x).charpoly.map (c.c : A →+* A) := by
  let e := Module.finBasis E B
  have hs : ⊤ ≤ Submodule.span E (Set.range fun i => star (e i)) := by
    intro b _
    rw [← star_star b, ← e.sum_repr (star b), star_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [star_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let e' := basisOfTopLeSpanOfCardEqFinrank _ hs (by simp)
  exact charpoly_eq_map_of_semilinear_basis (e.baseChange A) (e'.baseChange A) c.c (dag B c).toAddMonoidHom (dagger_smul c)
    (fun i => by simp [dagger_tmul₂, e']) _ _ fun m => by simp [adjointInvolution_mul]

theorem reducedNorm_dagger [Algebra.IsCentral E B] (hn : 0 < n) (hd : Module.finrank E B = n ^ 2)
    (c : Conj E A) (x : A ⊗[E] B) : reducedNorm₂ n A (dag B c x) = c.c (reducedNorm₂ n A x) := by
  obtain ⟨q, h⟩ := exists_isReducedCharpoly hn hd x
  have h2 : IsPrd n A (dag B c x) (q.map (c.c : A →+* A)) :=
    ⟨h.1.map _, by rw [← Polynomial.map_pow, h.2, charpoly_mulLeft_dagger, charpoly_mulRight_eq_charpoly_mulLeft hd]⟩
  rw [reducedNorm_eq_neg_one_pow_mul_coeff_zero₃ (unit_n E _ hn) h, reducedNorm_eq_neg_one_pow_mul_coeff_zero₃ (unit_n E _ hn) h2]
  simp

end

theorem reducedNormStatement_holds : ReducedNormStatement := fun n E _ _ _ B _ _ _ _ _ hn _ hd =>
  { ex := fun _ _ _ => exists_isReducedCharpoly hn hd
    uniq := fun _ _ _ _ _ _ h h' => root_uniq (unit_n E _ hn) h.1 h'.1 (h.2.trans h'.2.symm)
    root := fun _ _ _ => aeval_reducedCharpoly_eq_zero hn hd
    one := fun A _ _ => by rw [← map_one (algebraMap A _), reducedNorm_algebraMap₃ hn hd, one_pow]
    mul := fun _ _ _ => reducedNorm_mul_baseChange hn hd
    scal := fun _ _ _ => reducedNorm_algebraMap₃ hn hd
    map := fun _ _ _ _ _ _ => reducedNorm_map hn hd
    rat := fun _ _ _ => reducedNorm_one_tmul hn hd
    cp := fun _ _ _ => isPrd_charpoly_and_reducedNorm_eq_det (unit_n E _ hn)
    dag := fun _ _ _ => reducedNorm_dagger hn hd
    cont := fun _ _ _ _ _ => continuous_reducedNorm hn hd
    cx := complex_splitting_of_matrix_embedding hn hd }

end DefiniteUnitaryGroup
end
section

open scoped TensorProduct
open Polynomial

namespace DefiniteUnitaryGroup
variable {k D : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [CompleteSpace k]
  [DivisionRing D] [Algebra k D] [FiniteDimensional k D] {n : ℕ}

omit [IsUltrametricDist k] [CompleteSpace k] in
theorem natDegree_eq_of_isPrd (hn : 0 < n) (hd : Module.finrank k D = n ^ 2) {x : D} {q} (h : IsPrd n k x q) :
    q.natDegree = n := by
  have := congrArg natDegree h.2
  rw [h.1.natDegree_pow, LinearMap.charpoly_natDegree, hd, sq] at this
  exact Nat.eq_of_mul_eq_mul_left hn this

omit [IsUltrametricDist k] [CompleteSpace k] in
theorem minpoly_eq_of_isPrd_of_aeval_eq_zero (hn : 0 < n) {x : D} {q} (h : IsPrd n k x q) {L : Type} [Field L] [Algebra k L]
    (l : L) (hl : aeval l q = 0) : minpoly k l = minpoly k x := by
  have h1 : (LinearMap.mulLeft L ((1 : L) ⊗ₜ[k] x)).charpoly.IsRoot l := by
    rw [charpoly_mulLeft_one_tmul, ← h.2, IsRoot, eval_map_algebraMap, map_pow, hl, zero_pow hn.ne']
  rw [← Module.End.mem_spectrum_iff_isRoot_charpoly] at h1
  have h2 := spectrum.subset_polynomial_aeval _ ((minpoly k x).map (algebraMap k L)) ⟨l, h1, rfl⟩
  have h3 : aeval (LinearMap.mulLeft L ((1 : L) ⊗ₜ[k] x)) ((minpoly k x).map (algebraMap k L)) = 0 := by
    have e : LinearMap.mulLeft L ((1 : L) ⊗ₜ[k] x) =
      Algebra.lmul L _ (Algebra.TensorProduct.includeRight (R := k) (A := L) x) := rfl
    rw [e, aeval_algHom_apply, aeval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero,
      map_zero]
  rw [h3, spectrum.zero_eq, Set.mem_singleton_iff] at h2
  have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hx)
    (by simpa only [eval_map_algebraMap] using h2) (minpoly.monic hx)).symm

theorem norm_coeff_zero_eq_spectralValue_pow (hn : 0 < n) (hd : Module.finrank k D = n ^ 2) {x : D} {q} (h : IsPrd n k x q) :
    ‖q.coeff 0‖ = spectralValue (minpoly k x) ^ n := by
  let L := AlgebraicClosure k
  have hs : (q.map (algebraMap k L)).Splits := IsAlgClosed.splits _
  have h1 := hs.coeff_zero_eq_prod_roots_of_monic (h.1.map _)
  have h2 := congrArg (spectralMulAlgNorm k L) h1
  rw [coeff_map, spectralMulAlgNorm_def, spectralNorm_extends, map_mul, map_pow, map_neg_eq_map,
    map_one, one_pow, one_mul, map_multiset_prod, Multiset.map_congr rfl
      (g := fun _ => spectralValue (minpoly k x))] at h2
  · rw [h2, Multiset.map_const', Multiset.prod_replicate, ← hs.natDegree_eq_card_roots, natDegree_map,
      natDegree_eq_of_isPrd hn hd h]
  · intro l hl
    rw [spectralMulAlgNorm_def, spectralNorm, minpoly_eq_of_isPrd_of_aeval_eq_zero hn h l]
    rw [← eval_map_algebraMap]
    exact (mem_roots'.1 hl).2

omit [CompleteSpace k] in
theorem spectralValue_minpoly_one_add_le (x : D) :
    spectralValue (minpoly k (1 + x)) ≤ max 1 (spectralValue (minpoly k x)) := by
  have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  have : Fact (Irreducible (minpoly k x)) := ⟨minpoly.irreducible hx⟩
  let K := AdjoinRoot (minpoly k x)
  let j : K →ₐ[k] D :=
    Ideal.Quotient.liftₐ _ (aeval x) fun p hp => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hp
      simp
  have hj : j (AdjoinRoot.root _) = x := aeval_X x
  have : FiniteDimensional k K := FiniteDimensional.of_injective j.toLinearMap j.toRingHom.injective
  have h := isNonarchimedean_spectralNorm (K := k) (L := K) 1 (AdjoinRoot.root _)
  rw [spectralNorm_one, spectralNorm, spectralNorm, ← minpoly.algHom_eq j j.toRingHom.injective,
    ← minpoly.algHom_eq j j.toRingHom.injective (AdjoinRoot.root _), map_add, map_one, hj] at h
  exact h

theorem exists_abs (hn : 0 < n) (hd : Module.finrank k D = n ^ 2) (hu : IsUnit (n : k))
    (ex : ∀ x : D, ∃ q, IsPrd n k x q) (mul : ∀ x y : D, reducedNorm₂ n k (x * y) = reducedNorm₂ n k x * reducedNorm₂ n k y) :
    ∃ a : AbsoluteValue D ℝ, (∀ x, a x ^ n = ‖reducedNorm₂ n k x‖) ∧ (∀ x y, a (x + y) ≤ max (a x) (a y)) ∧
      (∀ c, a (algebraMap k D c) = ‖c‖) ∧ ∀ x, a x ≤ 1 → ∀ i, ‖(minpoly k x).coeff i‖ ≤ 1 := by
  let v : D → ℝ := fun x => spectralValue (minpoly k x)
  have h0 : ∀ x, 0 ≤ v x := fun x => spectralValue_nonneg _
  have h1 : ∀ x, v x ^ n = ‖reducedNorm₂ n k x‖ := fun x => by
    obtain ⟨q, h⟩ := ex x
    rw [reducedNorm_eq_neg_one_pow_mul_coeff_zero₃ hu h, norm_mul, norm_coeff_zero_eq_spectralValue_pow hn hd h]
    simp [v]
  have h2 : ∀ x y, v (x * y) = v x * v y := fun x y => by
    rw [← pow_left_inj₀ (h0 _) (mul_nonneg (h0 _) (h0 _)) hn.ne', mul_pow, h1, h1, h1, mul, norm_mul]
  have h3 : ∀ c, v (algebraMap k D c) = ‖c‖ := fun c => by
    simp only [v]
    rw [minpoly.eq_X_sub_C, spectralValue_X_sub_C]
  have h4 : v 1 = 1 := by simpa using h3 1
  have h5 : ∀ x, v x = 0 ↔ x = 0 := fun x => by
    refine ⟨fun h => by_contra fun hx => ?_, fun h => by simpa [h] using h3 0⟩
    have := h2 x x⁻¹
    rw [mul_inv_cancel₀ hx, h4, h] at this
    simp at this
  have h6 : ∀ x y, v (x + y) ≤ max (v x) (v y) := fun x y => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have e : x + y = x * (1 + x⁻¹ * y) := by rw [mul_add, mul_one, mul_inv_cancel_left₀ hx]
    have e2 : v y = v x * v (x⁻¹ * y) := by rw [← h2, mul_inv_cancel_left₀ hx]
    rw [e, h2, e2]
    refine (mul_le_mul_of_nonneg_left (spectralValue_minpoly_one_add_le (k := k) _) (h0 x)).trans_eq ?_
    rw [mul_max_of_nonneg _ _ (h0 x), mul_one]
  refine ⟨⟨⟨v, h2⟩, h0, h5, fun x y => (h6 x y).trans (max_le_add_of_nonneg (h0 _) (h0 _))⟩,
    h1, h6, h3, fun x hx => ?_⟩
  exact (spectralValue_le_one_iff (minpoly.monic (Algebra.IsIntegral.isIntegral x))).1 hx

end DefiniteUnitaryGroup
end
