import Gln.AnabelianGeometry.SectionConjecture.Statement.FundamentalGroups

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.CompletionDecomposition
open Filter NumberField IsDedekindDomain Polynomial
open scoped Cardinal TensorProduct

theorem exists_padic_hom (k : Type) [NormedField k] [CharZero k] [CompleteSpace k] (bdd : ∀ n : ℕ, ‖(n : k)‖ ≤ 1)
    (n : ℕ) (hn : n ≠ 0) (hn' : ‖(n : k)‖ < 1) : ∃ (p : ℕ) (_ : Fact p.Prime) (f : ℚ_[p] →+* k), Continuous f := by
  let u : AbsoluteValue ℚ ℝ := (NormedField.toAbsoluteValue k).comp (Rat.castHom k).injective
  have hu (q : ℚ) : u q = ‖(q : k)‖ := rfl
  obtain ⟨p, ⟨hp, he⟩, -⟩ := Rat.AbsoluteValue.equiv_padic_of_bounded (f := u)
    ⟨n, by simpa using hn, by rw [hu]; simpa using hn'.ne⟩ (fun m => by rw [hu]; simpa using bdd m)
  obtain ⟨c, hc0, hc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 he.symm
  let α := WithAbs (Rat.AbsoluteValue.padic p)
  let e : α ≃+* ℚ := WithAbs.equiv _
  have he1 (x : α) : ‖x‖ = Rat.AbsoluteValue.padic p (e x) := rfl
  let i : α →+* ℚ_[p] := (Rat.castHom _).comp e.toRingHom
  let f : α →+* k := (Rat.castHom _).comp e.toRingHom
  have hi : Isometry i := AddMonoidHomClass.isometry_of_norm i fun x => by
    rw [he1]; exact Padic.eq_padicNorm (e x)
  have hd : DenseRange i := (Padic.denseRange_ratCast p).mono (by rintro _ ⟨q, rfl⟩; exact ⟨e.symm q, by simp [i]⟩)
  have hf : UniformContinuous f := by
    refine uniformContinuous_of_tendsto_zero ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : (fun x : α => ‖f x‖) = fun x : α => ‖x‖ ^ c := funext fun x => (congrFun hc (e x)).symm
    rw [h1]
    exact (continuous_norm.rpow_const fun _ => .inr hc0.le).tendsto' 0 0 (by simp [hc0.ne'])
  exact ⟨p, hp, IsDenseInducing.extendRingHom hi.isUniformInducing hd hf,
    (uniformContinuous_uniformly_extend hi.isUniformInducing hd hf).continuous⟩

theorem padic (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) : #(v.adicCompletion K) ≤ 𝔠 ∧
    ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra ℚ_[p] (v.adicCompletion K)), FiniteDimensional ℚ_[p] (v.adicCompletion K) := by
  have : CharZero (v.adicCompletion K) := algebraRat.charZero _
  obtain ⟨p, hp, f, hf⟩ := exists_padic_hom (v.adicCompletion K)
    (fun n => by simpa using FinitePlace.norm_le_one K v (n : 𝓞 K)) (Ideal.absNorm v.asIdeal)
    (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot) (by simpa using (FinitePlace.norm_lt_one_iff_mem K v _).2 (Ideal.absNorm_mem v.asIdeal))
  let : Algebra ℚ_[p] (v.adicCompletion K) := f.toAlgebra
  have : ContinuousSMul ℚ_[p] (v.adicCompletion K) := continuousSMul_of_algebraMap _ _ hf
  let b := Module.finBasis ℚ K
  let W := Submodule.span ℚ_[p] (Set.range fun i => algebraMap K (v.adicCompletion K) (b i))
  have : FiniteDimensional ℚ_[p] W := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have hW : W = ⊤ := by
    refine eq_top_iff.2 fun x _ => (v.denseRange_algebraMap K).induction_on (p := fun x => x ∈ W) x W.closed_of_finiteDimensional fun a => ?_
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    have : algebraMap K (v.adicCompletion K) (b.repr a i • b i) = ((b.repr a i : ℚ) : ℚ_[p]) • algebraMap K (v.adicCompletion K) (b i) := by
      rw [Rat.smul_def, map_mul, map_ratCast, Algebra.smul_def, map_ratCast]
    rw [this]
    exact W.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have : FiniteDimensional ℚ_[p] (v.adicCompletion K) := ⟨⟨(Set.finite_range _).toFinset, by rw [Set.Finite.coe_toFinset]; exact hW⟩⟩
  refine ⟨(Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le ?_ Cardinal.aleph0_le_continuum), p, hp, inferInstance, this⟩
  refine Cardinal.mk_quotient_le.trans ((Cardinal.mk_subtype_le _).trans_eq ?_)
  rw [← Cardinal.power_def, Cardinal.mk_nat, Cardinal.mkRat, Cardinal.aleph0_power_aleph0]

theorem eventually_mem {E : Type} [Field E] [CharZero E] (a : E) (ha : IsAlgebraic ℚ a) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ O : ValuationSubring E, (p : E) ∈ O.nonunits → a ∈ O := by
  obtain ⟨N, hN, hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).2 ha).exists_integral_multiple
  filter_upwards [eventually_gt_atTop N.natAbs] with p hp hp' O hO
  have h1 : (N : E) * a ∈ O := by
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hi.tower_top (A := O))
    rw [zsmul_eq_mul] at hy
    exact hy ▸ y.2
  have h2 : IsCoprime N (p : ℤ) := Int.isCoprime_iff_gcd_eq_one.2
    ((Nat.coprime_of_lt_prime (Int.natAbs_ne_zero.2 hN) hp hp').symm)
  have h3 : (N : E)⁻¹ ∈ O := by
    by_contra h
    obtain ⟨x, y, hxy⟩ := h2
    have h4 : (N : O) ∈ IsLocalRing.maximalIdeal O := ValuationSubring.coe_mem_nonunits_iff.1
      ((ValuationSubring.mem_nonunits_iff_or _).2 (.inr (by simpa using h)))
    have h5 : (p : O) ∈ IsLocalRing.maximalIdeal O := ValuationSubring.coe_mem_nonunits_iff.1 (by simpa using hO)
    have h6 : (x : O) * N + y * p = 1 := by exact_mod_cast congrArg (Int.cast (R := O)) hxy
    exact (Ideal.ne_top_iff_one _).1 (IsLocalRing.maximalIdeal.isMaximal O).ne_top
      (h6 ▸ add_mem (Ideal.mul_mem_left _ _ h4) (Ideal.mul_mem_left _ _ h5))
  have := mul_mem h3 h1
  rwa [inv_mul_cancel_left₀ (Int.cast_ne_zero.2 hN)] at this

theorem finite (K : Type) [Field K] [NumberField K] (H : Subgroup (Gal K)) (A : Finset (AlgebraicClosure K)) (hH : IsOpen (H : Set (Gal K))) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ O : ValuationSubring (AlgebraicClosure K), (p : AlgebraicClosure K) ∈ O.nonunits →
      (∀ a ∈ A, a ∈ O ∧ a⁻¹ ∈ O) ∧ ∀ σ : Gal K, Inertial O σ → σ ∈ H := by
  classical
  have alg : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := .trans ℚ K _
  have ev (a : AlgebraicClosure K) := eventually_mem a (alg.isAlgebraic a)
  obtain ⟨L, hL, hs⟩ := (krullTopology_mem_nhds_one_iff K _ _).1 (hH.mem_nhds H.one_mem)
  let b := Module.finBasis K L
  filter_upwards [(eventually_all_finset A).2 fun a _ => (ev a).and (ev a⁻¹), eventually_all.2 fun i => ev (b i),
    eventually_all.2 fun i => (eventually_all_finset ((minpoly K (b i : AlgebraicClosure K)).aroots (AlgebraicClosure K)).toFinset).2
      fun c _ => ev (c - b i)⁻¹] with p h1 h2 h3 hp O hO
  refine ⟨fun a ha => ⟨(h1 a ha).1 hp O hO, (h1 a ha).2 hp O hO⟩, fun σ hσ => hs ?_⟩
  have hσ' (i) : σ (b i) = b i := by
    rcases (ValuationSubring.mem_nonunits_iff_or _).1 (hσ.2 _ (h2 i hp O hO)) with h | h
    · exact sub_eq_zero.1 h
    · refine absurd (h3 i _ ?_ hp O hO) h
      rw [Multiset.mem_toFinset, mem_aroots]
      exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), by rw [aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  have : σ.toLinearMap ∘ₗ L.val.toLinearMap = L.val.toLinearMap := b.ext hσ'
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => LinearMap.congr_fun this ⟨x, hx⟩

end SectionsAndComplements.FunctionField₂.CompletionDecomposition
