import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Statements.IntermediateStatements

namespace AbsoluteGrothendieck.SecondMomentModules.Pure
open Polynomial

noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]

theorem cyc_irred (k : ℕ) : Irreducible (cyclotomic (p ^ (k + 1)) ℚ_[p]) := by
  classical
  set g : ℤ_[p][X] := (cyclotomic (p ^ (k + 1)) ℤ_[p]).comp (X + C 1) with hg
  have hmon : g.Monic :=
    (cyclotomic.monic _ _).comp (monic_X_add_C 1) (by rw [natDegree_X_add_C]; exact one_ne_zero)
  have hE0 := cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p k
  have hmapg : g = ((cyclotomic (p ^ (k + 1)) ℤ).comp (X + 1)).map (Int.castRingHom ℤ_[p]) := by
    simp [hg, Polynomial.map_comp, map_cyclotomic]
  have hinj : Function.Injective (Int.castRingHom ℤ_[p]) := Int.cast_injective
  have hdeg : g.natDegree = ((cyclotomic (p ^ (k + 1)) ℤ).comp (X + 1)).natDegree := by
    rw [hmapg]; exact natDegree_map_eq_of_injective hinj _
  have hmax : IsLocalRing.maximalIdeal ℤ_[p] = Ideal.span {(p : ℤ_[p])} :=
    PadicInt.maximalIdeal_eq_span_p
  have hmem : ∀ {n : ℕ}, n < g.natDegree → g.coeff n ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    intro n hn
    rw [hdeg] at hn
    have h1 := hE0.mem hn
    rw [Submodule.mem_span_singleton] at h1
    obtain ⟨a, ha⟩ := h1
    rw [hmapg, coeff_map, ← ha, hmax]
    simp only [smul_eq_mul, eq_intCast, Int.cast_mul, Int.cast_natCast]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hc0 : g.coeff 0 = (p : ℤ_[p]) := by
    rw [coeff_zero_eq_eval_zero, hg, eval_comp]
    simp only [eval_add, eval_X, eval_C, zero_add]
    exact eval_one_cyclotomic_prime_pow k
  have hnot : g.coeff 0 ∉ (IsLocalRing.maximalIdeal ℤ_[p]) ^ 2 := by
    rw [hc0, hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨c, hc⟩
    have h2 := congrArg norm hc
    rw [norm_mul, norm_pow, PadicInt.norm_p] at h2
    have hc1 : ‖c‖ ≤ 1 := PadicInt.norm_le_one c
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
    have hpi : 0 < (p : ℝ)⁻¹ := by positivity
    have hpi1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    nlinarith [norm_nonneg c]
  have hE : g.IsEisensteinAt (IsLocalRing.maximalIdeal ℤ_[p]) :=
    hmon.isEisensteinAt_of_mem_of_notMem (IsLocalRing.maximalIdeal.isMaximal _).ne_top hmem hnot
  have hpos : 0 < g.natDegree := by
    rw [hg, natDegree_comp, natDegree_X_add_C, mul_one, natDegree_cyclotomic]
    exact Nat.totient_pos.2 (pow_pos hp.out.pos _)
  have hirr : Irreducible g :=
    hE.irreducible (IsLocalRing.maximalIdeal.isMaximal _).isPrime hmon.isPrimitive hpos
  have hirrQ : Irreducible (g.map (algebraMap ℤ_[p] ℚ_[p])) :=
    (hmon.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[p])).1 hirr
  have heq : g.map (algebraMap ℤ_[p] ℚ_[p]) = taylorEquiv (1 : ℚ_[p]) (cyclotomic (p ^ (k + 1)) ℚ_[p]) := by
    rw [hg, Polynomial.map_comp, map_cyclotomic]
    show _ = taylor (1 : ℚ_[p]) _
    rw [taylor_apply]
    simp
  rw [heq] at hirrQ
  exact (MulEquiv.irreducible_iff (taylorEquiv (1 : ℚ_[p]))).1 hirrQ

theorem trace_lsmul_restrictScalars {K L M : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [AddCommGroup M] [Module K M] [Module L M] [IsScalarTower K L M] [FiniteDimensional L M]
    (x : L) :
    LinearMap.trace K M ((LinearMap.lsmul L M x).restrictScalars K) =
      Module.finrank L M • Algebra.trace K L x := by
  classical
  let b := Module.Free.chooseBasis K L
  let c := Module.Free.chooseBasis L M
  rw [LinearMap.trace_eq_matrix_trace K (b.smulTower c), Algebra.trace_eq_matrix_trace b x,
    Module.finrank_eq_card_chooseBasisIndex]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, LinearMap.toMatrix_apply,
    Module.Basis.smulTower_apply, Module.Basis.smulTower_repr, Algebra.leftMulMatrix_eq_repr_mul,
    LinearMap.restrictScalars_apply, LinearMap.lsmul_apply, smul_smul, map_smul,
    Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same,
    Finset.sum_const, Finset.card_univ, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

theorem trace_pow_cyc {M : Type*} [AddCommGroup M] [Module ℚ_[p] M] [FiniteDimensional ℚ_[p] M]
    (k b : ℕ) (hb : b.Coprime p) (Y : Module.End ℚ_[p] M)
    (hY : aeval Y (cyclotomic (p ^ (k + 1)) ℚ_[p]) = 0) :
    LinearMap.trace ℚ_[p] M (Y ^ b) = LinearMap.trace ℚ_[p] M Y := by
  classical
  set Φ := cyclotomic (p ^ (k + 1)) ℚ_[p] with hΦ
  have : Fact (Irreducible Φ) := ⟨cyc_irred p k⟩
  have hΦm : Φ.Monic := cyclotomic.monic _ _
  have : Module.Finite ℚ_[p] (AdjoinRoot Φ) := hΦm.finite_adjoinRoot
  let ζ : AdjoinRoot Φ := AdjoinRoot.root Φ
  have hI : ∀ a ∈ Ideal.span {Φ}, aeval Y a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp [hY]
  let ρ : AdjoinRoot Φ →ₐ[ℚ_[p]] Module.End ℚ_[p] M :=
    Ideal.Quotient.liftₐ (Ideal.span {Φ}) (aeval Y) hI
  have hρ : ρ ζ = Y := by
    show Ideal.Quotient.liftₐ (Ideal.span {Φ}) (aeval Y) hI (Ideal.Quotient.mk _ X) = Y
    rw [Ideal.Quotient.liftₐ_apply]
    erw [Ideal.Quotient.lift_mk]
    simp
  let _ : Module (AdjoinRoot Φ) M := Module.compHom M ρ.toRingHom
  have : IsScalarTower ℚ_[p] (AdjoinRoot Φ) M := ⟨fun a l m => by
    show ρ (a • l) m = a • ρ l m
    rw [Algebra.smul_def, map_mul, AlgHom.commutes]
    rfl⟩
  have : FiniteDimensional (AdjoinRoot Φ) M :=
    Module.Finite.of_restrictScalars_finite ℚ_[p] (AdjoinRoot Φ) M
  have hsm : ∀ x : AdjoinRoot Φ, ρ x = (LinearMap.lsmul (AdjoinRoot Φ) M x).restrictScalars ℚ_[p] :=
    fun x => by ext m; rfl
  have : CharZero (AdjoinRoot Φ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ_[p] (AdjoinRoot Φ)).injective
  have : NeZero ((p ^ (k + 1) : ℕ) : AdjoinRoot Φ) :=
    ⟨Nat.cast_ne_zero.2 (pow_ne_zero _ hp.out.ne_zero)⟩
  have hζ : IsPrimitiveRoot ζ (p ^ (k + 1)) := by
    rw [← isRoot_cyclotomic_iff]
    have h := AdjoinRoot.isRoot_root Φ
    have e : Φ.map (AdjoinRoot.of Φ) = cyclotomic (p ^ (k + 1)) (AdjoinRoot Φ) := map_cyclotomic _ _
    rwa [e] at h
  have hζb : aeval (ζ ^ b) Φ = 0 := by
    have h := (isRoot_cyclotomic_iff (R := AdjoinRoot Φ)).2
      (hζ.pow_of_coprime b (Nat.Coprime.pow_right _ hb))
    have e : Φ.map (algebraMap ℚ_[p] (AdjoinRoot Φ)) = cyclotomic (p ^ (k + 1)) (AdjoinRoot Φ) :=
      map_cyclotomic _ _
    rw [aeval_def, ← eval_map, e]
    exact h
  have hJ : ∀ a ∈ Ideal.span {Φ}, aeval (ζ ^ b) a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp [hζb]
  let σ₀ : AdjoinRoot Φ →ₐ[ℚ_[p]] AdjoinRoot Φ :=
    Ideal.Quotient.liftₐ (Ideal.span {Φ}) (aeval (ζ ^ b)) hJ
  have hσ : σ₀ ζ = ζ ^ b := by
    show Ideal.Quotient.liftₐ (Ideal.span {Φ}) (aeval (ζ ^ b)) hJ (Ideal.Quotient.mk _ X) = ζ ^ b
    rw [Ideal.Quotient.liftₐ_apply]
    erw [Ideal.Quotient.lift_mk]
    simp
  have hinj : Function.Injective σ₀ := σ₀.toRingHom.injective
  have hsurj : Function.Surjective σ₀ :=
    (LinearMap.injective_iff_surjective (f := σ₀.toLinearMap)).1 hinj
  let σ := AlgEquiv.ofBijective σ₀ ⟨hinj, hsurj⟩
  have htr : Algebra.trace ℚ_[p] (AdjoinRoot Φ) (ζ ^ b) = Algebra.trace ℚ_[p] (AdjoinRoot Φ) ζ := by
    rw [← hσ]
    exact Algebra.trace_eq_of_algEquiv σ ζ
  have key : LinearMap.trace ℚ_[p] M (ρ (ζ ^ b)) = LinearMap.trace ℚ_[p] M (ρ ζ) := by
    rw [hsm, hsm, trace_lsmul_restrictScalars, trace_lsmul_restrictScalars, htr]
  rwa [map_pow, hρ] at key

theorem coe_aeval_restrict_apply {M : Type*} [AddCommGroup M] [Module ℚ_[p] M] (T : Module.End ℚ_[p] M)
    (W : Submodule ℚ_[p] M) (hW : ∀ x ∈ W, T x ∈ W) (q : ℚ_[p][X]) (x : W) :
    ((aeval (T.restrict hW) q) x : M) = aeval T q (x : M) := by
  induction q using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial k a =>
    rw [aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.End.mul_apply,
      Module.End.pow_restrict k hW, LinearMap.restrict_apply]
    simp [Module.algebraMap_end_apply]

theorem mapsTo_ker {M : Type*} [AddCommGroup M] [Module ℚ_[p] M] (T : Module.End ℚ_[p] M)
    (j : ℕ) (q : ℚ_[p][X]) :
    ∀ x ∈ LinearMap.ker (aeval T q), (T ^ j) x ∈ LinearMap.ker (aeval T q) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  have hc := ((Commute.all q (Polynomial.X ^ j)).map (aeval T)).eq
  rw [map_pow, aeval_X] at hc
  rw [← Module.End.mul_apply, hc, Module.End.mul_apply, hx, map_zero]

theorem T3a_aux (n : ℕ) : ∀ (M : Type) [AddCommGroup M] [Module ℚ_[p] M]
    [FiniteDimensional ℚ_[p] M] (T : Module.End ℚ_[p] M) (b : ℕ), T ^ p ^ n = 1 → b.Coprime p →
    LinearMap.trace ℚ_[p] M (T ^ b) = LinearMap.trace ℚ_[p] M T := by
  induction n with
  | zero =>
    intro M _ _ _ T b hT hb
    rw [pow_zero, pow_one] at hT
    subst hT
    rw [one_pow]
  | succ n ih =>
    intro M _ _ _ T b hT hb
    classical
    set A : ℚ_[p][X] := Polynomial.X ^ p ^ n - 1 with hA
    set B : ℚ_[p][X] := cyclotomic (p ^ (n + 1)) ℚ_[p] with hB
    have hcopQ : IsCoprime (Polynomial.X ^ p ^ n - 1 : ℚ[X]) (cyclotomic (p ^ (n + 1)) ℚ) := by
      rw [← prod_cyclotomic_eq_X_pow_sub_one (pow_pos hp.out.pos n)]
      refine IsCoprime.prod_left fun i hi => cyclotomic.isCoprime_rat ?_
      rintro rfl
      have h1 := Nat.divisor_le hi
      have h2 : p ^ n < p ^ (n + 1) := Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self n)
      omega
    have hcop : IsCoprime A B := by
      have h := hcopQ.map (Polynomial.mapRingHom (algebraMap ℚ ℚ_[p]))
      simpa [Polynomial.map_sub, Polynomial.map_pow, map_cyclotomic, hA, hB] using h
    have hAB : aeval T (A * B) = 0 := by
      rw [mul_comm, hA, hB, cyclotomic_prime_pow_mul_X_pow_sub_one]
      simp [hT]
    let N : Fin 2 → Submodule ℚ_[p] M := ![LinearMap.ker (aeval T A), LinearMap.ker (aeval T B)]
    have hcompl : IsCompl (LinearMap.ker (aeval T A)) (LinearMap.ker (aeval T B)) := by
      refine ⟨disjoint_ker_aeval_of_isCoprime T hcop, codisjoint_iff.2 ?_⟩
      rw [sup_ker_aeval_eq_ker_aeval_mul_of_coprime T hcop, hAB, LinearMap.ker_zero]
    have hint : DirectSum.IsInternal N :=
      (DirectSum.isInternal_submodule_iff_isCompl N (i := 0) (j := 1) (by decide)
        (by ext x; fin_cases x <;> simp)).2 hcompl
    have hf : ∀ i, Set.MapsTo T (N i) (N i) := by
      intro i; fin_cases i
      · intro x hx
        have h := mapsTo_ker p T 1 A x hx
        rw [pow_one] at h
        exact h
      · intro x hx
        have h := mapsTo_ker p T 1 B x hx
        rw [pow_one] at h
        exact h
    have hfb : ∀ i, Set.MapsTo (T ^ b) (N i) (N i) := by
      intro i; fin_cases i
      · exact mapsTo_ker p T b A
      · exact mapsTo_ker p T b B
    have comp : ∀ (W : Submodule ℚ_[p] M) (hW : ∀ x ∈ W, T x ∈ W) (hWb : ∀ x ∈ W, (T ^ b) x ∈ W),
        ((∀ x ∈ W, aeval T A x = 0) ∨ (∀ x ∈ W, aeval T B x = 0)) →
        LinearMap.trace ℚ_[p] W ((T ^ b).restrict hWb) = LinearMap.trace ℚ_[p] W (T.restrict hW) := by
      intro W hW hWb h
      rw [← Module.End.pow_restrict b hW hWb]
      rcases h with h | h
      · refine ih W (T.restrict hW) b ?_ hb
        have h0 : aeval (T.restrict hW) A = 0 := by
          ext x; rw [coe_aeval_restrict_apply p T W hW A x, h x x.2]; rfl
        simpa [hA, sub_eq_zero] using h0
      · refine trace_pow_cyc p n b hb (T.restrict hW) ?_
        ext x; rw [coe_aeval_restrict_apply p T W hW B x, h x x.2]; rfl
    rw [LinearMap.trace_eq_sum_trace_restrict hint hfb, LinearMap.trace_eq_sum_trace_restrict hint hf]
    refine Finset.sum_congr rfl fun i _ => comp (N i) (hf i) (hfb i) ?_
    fin_cases i
    · exact Or.inl fun x hx => hx
    · exact Or.inr fun x hx => hx

theorem T3a_thm : TracePowCoprimeEqTrace p := fun M _ _ _ T n b hT hb => T3a_aux p n M T b hT hb

end
end AbsoluteGrothendieck.SecondMomentModules.Pure
