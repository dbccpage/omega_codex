import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.Defs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

theorem aut_gen (R A B : Type) [CommRing R] [IsDomain R] [Countable R] [Field A] [Field B]
    [IsAlgClosed A] [IsAlgClosed B] [Algebra R A] [Algebra R B] [FaithfulSMul R A]
    [FaithfulSMul R B] (hA : Cardinal.aleph0 < Cardinal.mk A) (h : Cardinal.mk A = Cardinal.mk B) :
    ∃ σ : A ≃+* B, ∀ r, σ (algebraMap R A r) = algebraMap R B r := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R A
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R B
  have h1 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    Cardinal.mk_le_aleph0 hA
  have h2 := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
    Cardinal.mk_le_aleph0 (h ▸ hA)
  obtain ⟨e⟩ := Cardinal.eq.1 (h1.symm.trans (h.trans h2))
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let E := hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv R e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv A B E.toRingEquiv, fun r => ?_⟩
  have h3 := IsAlgClosure.equivOfEquiv_algebraMap A B E.toRingEquiv (algebraMap R _ r)
  have h4 : E.toRingEquiv (algebraMap R _ r) = algebraMap R _ r := E.commutes r
  rw [h4] at h3
  exact h3

theorem aut_dom {R : Type} [CommRing R] [IsDomain R] [Countable R] (f f' : R →+* ℂ)
    (hf : Function.Injective f) (hf' : Function.Injective f') :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (f x) = f' x :=
  @aut_gen R ℂ ℂ _ _ _ _ _ _ _ f.toAlgebra f'.toAlgebra
    ((@faithfulSMul_iff_algebraMap_injective R ℂ _ _ f.toAlgebra).2 hf)
    ((@faithfulSMul_iff_algebraMap_injective R ℂ _ _ f'.toAlgebra).2 hf')
    (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum) rfl

theorem ext_hom {L : Type} [Field L] [Countable L] (f f' : L →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (f x) = f' x := aut_dom f f' f.injective f'.injective

theorem aut_alg {F R : Type} [Field F] [Algebra F ℂ] [CommRing R] [IsDomain R] [Countable R]
    [Algebra F R] (f f' : R →ₐ[F] ℂ) (hf : Function.Injective f) (hf' : Function.Injective f') :
    ∃ γ : ℂ ≃ₐ[F] ℂ, ∀ x, γ (f x) = f' x := by
  obtain ⟨σ, h⟩ := aut_dom (f : R →+* ℂ) (f' : R →+* ℂ) hf hf'
  refine ⟨AlgEquiv.ofRingEquiv (f := σ) fun a => ?_, h⟩
  have := h (algebraMap F R a)
  simpa using this

theorem aut_poly_countable (F : Type) [Field F] [Countable F] : Countable (Polynomial F) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  exact Polynomial.cardinalMk_le_max.trans (max_le Cardinal.mk_le_aleph0 le_rfl)

theorem orbit_deg {F : Type} [Field F] [Algebra F ℂ] [Countable F] {x : ℂ} (S : Finset ℂ)
    (h : ∀ γ : ℂ ≃ₐ[F] ℂ, γ x ∈ S) : IsIntegral F x ∧ (minpoly F x).natDegree ≤ S.card := by
  classical
  have := aut_poly_countable F
  have : CharZero F := RingHom.charZero (algebraMap F ℂ)
  have hx : IsIntegral F x := by
    by_contra hx
    have tr : ∀ m : ℕ, Function.Injective (Polynomial.aeval (R := F) (x + m)) := fun m => by
      rw [← transcendental_iff_injective]
      intro ha
      have hm : IsIntegral F (m : ℂ) := by
        have := isIntegral_algebraMap (R := F) (A := ℂ) (x := (m : F))
        simpa using this
      exact hx (by simpa using ha.isIntegral.sub hm)
    have hm : ∀ m : ℕ, x + m ∈ (S : Set ℂ) := fun m => by
      obtain ⟨γ, hγ⟩ := aut_alg _ _ (tr 0) (tr m)
      have h1 := hγ Polynomial.X
      simp only [Polynomial.aeval_X, Nat.cast_zero, add_zero] at h1
      rw [← h1]; exact h γ
    exact Set.infinite_of_injective_forall_mem (f := fun m : ℕ => x + m)
      (fun a b hab => by simpa using hab) hm S.finite_toSet
  refine ⟨hx, ?_⟩
  have irr := minpoly.irreducible hx
  have : Fact (Irreducible (minpoly F x)) := ⟨irr⟩
  have : Countable (AdjoinRoot (minpoly F x)) := AdjoinRoot.mk_surjective.countable
  rw [← Polynomial.card_rootSet_eq_natDegree (K := ℂ) irr.separable (IsAlgClosed.splits _),
    ← Set.toFinset_card]
  refine Finset.card_le_card fun y hy => ?_
  rw [Set.mem_toFinset, Polynomial.mem_rootSet] at hy
  have inj : ∀ f : AdjoinRoot (minpoly F x) →ₐ[F] ℂ, Function.Injective f :=
    fun f => f.toRingHom.injective
  obtain ⟨γ, hγ⟩ := aut_alg
    (AdjoinRoot.liftAlgHom (minpoly F x) (Algebra.ofId F ℂ) x (minpoly.aeval F x))
    (AdjoinRoot.liftAlgHom (minpoly F x) (Algebra.ofId F ℂ) y hy.2)
    (inj _) (inj _)
  have h1 := hγ (AdjoinRoot.root _)
  erw [AdjoinRoot.liftAlgHom_root, AdjoinRoot.liftAlgHom_root] at h1
  rw [← h1]; exact h γ

theorem fixed_mem {F : Type} [Field F] [Algebra F ℂ] [Countable F] {x : ℂ}
    (h : ∀ γ : ℂ ≃ₐ[F] ℂ, γ x = x) : x ∈ Set.range (algebraMap F ℂ) := by
  obtain ⟨h1, h2⟩ := orbit_deg (F := F) (x := x) {x} (fun γ => by simp [h γ])
  rw [Finset.card_singleton] at h2
  exact minpoly.natDegree_eq_one_iff.1 (le_antisymm h2 (minpoly.natDegree_pos h1))

theorem fixed_mem_int (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] {x : ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ F, σ z = z) → σ x = x) : x ∈ F := by
  have : Countable F := Countable.of_equiv _ (Module.finBasis ℚ F).equivFun.toEquiv.symm
  obtain ⟨y, rfl⟩ := fixed_mem (F := F) (x := x) fun γ =>
    h γ.toRingEquiv fun z hz => γ.commutes (⟨z, hz⟩ : F)
  exact y.2

theorem aut_bound {x : ℂ} (h : IsIntegral ℤ x) : ∃ H : ℝ, IsSmallAlgebraicInteger H x := by
  obtain ⟨H, hH⟩ := (((minpoly ℤ x).rootSet_finite ℂ).image (fun z => ‖z‖)).bddAbove
  refine ⟨H, h, fun σ => hH ⟨σ x, ?_, rfl⟩⟩
  rw [Polynomial.mem_rootSet]
  refine ⟨minpoly.ne_zero h, ?_⟩
  have := Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toIntAlgHom x (minpoly ℤ x)
  rw [minpoly.aeval, map_zero] at this
  exact this

theorem exists_nat_mul_isSmallAlgebraicInteger {x : ℂ} (h : IsAlgebraic ℚ x) : ∃ (d : ℕ) (H : ℝ), d ≠ 0 ∧ IsSmallAlgebraicInteger H (d * x) := by
  obtain ⟨d, hd, hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h).exists_integral_multiple
  have h1 : IsIntegral ℤ ((d.natAbs : ℂ) * x) := by
    rw [zsmul_eq_mul] at hi
    rcases Int.natAbs_eq d with h2 | h2
    · rw [h2, Int.cast_natCast] at hi; exact hi
    · rw [h2, Int.cast_neg, Int.cast_natCast, neg_mul] at hi; simpa using hi.neg
  obtain ⟨H, hH⟩ := aut_bound h1
  exact ⟨_, H, Int.natAbs_ne_zero.2 hd, hH⟩

theorem IsSmallAlgebraicInteger.mono {H H' : ℝ} {x : ℂ} (h : IsSmallAlgebraicInteger H x) (k : H ≤ H') : IsSmallAlgebraicInteger H' x :=
  ⟨h.1, fun σ => (h.2 σ).trans k⟩
theorem IsSmallAlgebraicInteger.mul {H H' : ℝ} {x y : ℂ} (h : IsSmallAlgebraicInteger H x) (k : IsSmallAlgebraicInteger H' y) : IsSmallAlgebraicInteger (H * H') (x * y) :=
  ⟨h.1.mul k.1, fun σ => by
    rw [map_mul, norm_mul]
    exact mul_le_mul (h.2 σ) (k.2 σ) (norm_nonneg _) ((norm_nonneg _).trans (h.2 σ))⟩
theorem IsSmallAlgebraicInteger.add {H H' : ℝ} {x y : ℂ} (h : IsSmallAlgebraicInteger H x) (k : IsSmallAlgebraicInteger H' y) : IsSmallAlgebraicInteger (H + H') (x + y) :=
  ⟨h.1.add k.1, fun σ => by
    rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (h.2 σ) (k.2 σ))⟩
theorem IsSmallAlgebraicInteger.pow {H : ℝ} {x : ℂ} (h : IsSmallAlgebraicInteger H x) (j : ℕ) : IsSmallAlgebraicInteger (H ^ j) (x ^ j) :=
  ⟨h.1.pow j, fun σ => by
    rw [map_pow, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h.2 σ) j⟩
theorem IsSmallAlgebraicInteger.sum {J : Type} (s : Finset J) {H : J → ℝ} {x : J → ℂ} (h : ∀ j ∈ s, IsSmallAlgebraicInteger (H j) (x j)) :
    IsSmallAlgebraicInteger (∑ j ∈ s, H j) (∑ j ∈ s, x j) :=
  ⟨IsIntegral.sum _ fun j hj => (h j hj).1, fun σ => by
    rw [map_sum]; exact norm_sum_le_of_le _ fun j hj => (h j hj).2 σ⟩
theorem aut_int (a : ℤ) : IsIntegral ℤ (a : ℂ) := isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := a)
theorem isSmallAlgebraicInteger_natCast (m : ℕ) : IsSmallAlgebraicInteger m m := ⟨by exact_mod_cast aut_int m, fun σ => by simp⟩
theorem small_gaussianInt (a b : ℤ) : IsSmallAlgebraicInteger ‖(a : ℂ) + b * I‖ ((a : ℂ) + b * I) := by
  have hI : IsIntegral ℤ I := IsIntegral.of_pow (n := 2) two_pos (by
    rw [I_sq]; exact isIntegral_one.neg)
  refine ⟨(aut_int a).add ((aut_int b).mul hI), fun σ => ?_⟩
  have h : σ I ^ 2 = I ^ 2 := by rw [← map_pow, I_sq]; simp
  rw [map_add, map_mul, map_intCast, map_intCast]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
  · rw [h]
  · rw [h, ← Complex.norm_conj]; simp
theorem exists_common_denominator_small_family {J : Type} [Finite J] {x : J → ℂ} (h : ∀ j, IsAlgebraic ℚ (x j)) :
    ∃ (d : ℕ) (H : ℝ), d ≠ 0 ∧ 1 ≤ H ∧ ∀ j, IsSmallAlgebraicInteger H (d * x j) := by
  have := Fintype.ofFinite J
  choose d H hd hs using fun j => exists_nat_mul_isSmallAlgebraicInteger (h j)
  have h1 : ∀ j, ∃ H', IsSmallAlgebraicInteger H' (((∏ i, d i : ℕ) : ℂ) * x j) := fun j => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ j)
    refine ⟨c * H j, ?_⟩
    rw [hc]
    convert (isSmallAlgebraicInteger_natCast c).mul (hs j) using 1
    push_cast; ring
  choose H' hH' using h1
  obtain ⟨B, hB⟩ := (Set.finite_range H').bddAbove
  exact ⟨_, max 1 B, Finset.prod_ne_zero_iff.2 fun j _ => hd j, le_max_left _ _,
    fun j => (hH' j).mono ((hB ⟨j, rfl⟩).trans (le_max_right _ _))⟩

end MumfordTateTateForms
