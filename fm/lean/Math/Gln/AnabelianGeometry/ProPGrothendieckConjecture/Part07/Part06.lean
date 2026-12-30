import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part07

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields
open Cardinal

theorem exists_algebraicIndependent_near_int (q : ℕ) [Fact q.Prime] (ι : Type) (hι : #ι ≤ ℵ₀) (z : ι → ℤ) :
    ∃ τ : ι → PadicAlgCl q, AlgebraicIndependent ℤ τ ∧ ∀ i, ‖τ i - z i‖ < 1 := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℤ (PadicAlgCl q)
  have h1 : ℵ₀ < #(PadicAlgCl q) := (aleph0_lt_continuum.trans_le
    (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[q])).trans_le
    (mk_le_of_injective (algebraMap ℚ_[q] (PadicAlgCl q)).injective)
  have h2 := IsAlgClosed.cardinal_le_max_transcendence_basis' _ hs
  have h3 : #ι ≤ #s := by
    by_contra h
    have : #s ≤ ℵ₀ := (not_le.1 h).le.trans hι
    exact absurd (h2.trans (max_le (max_le (by simp) this) le_rfl)) (not_le.2 h1)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 h3
  have hb := hs.1.comp e e.injective
  have hk : ∀ x : PadicAlgCl q, ∃ k : ℕ, ‖(q : PadicAlgCl q) ^ k * x‖ < 1 := by
    intro x
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_prime_padicAlgCl_lt_one q)).mul_const ‖x‖
    rw [zero_mul] at this
    obtain ⟨k, hk⟩ := (this.eventually (gt_mem_nhds zero_lt_one)).exists
    exact ⟨k, by rwa [norm_mul, norm_pow]⟩
  choose k hk using hk
  have hq : ∀ n : ℕ, (q : ℤ) ^ n ≠ 0 := fun n => pow_ne_zero _ (Int.natCast_ne_zero.2 (Fact.out : q.Prime).ne_zero)
  refine ⟨_, hb.polynomial_aeval_of_transcendental
    (f := fun i => Polynomial.C ((q : ℤ) ^ k (e i)) * Polynomial.X + Polynomial.C (z i)) fun i => ?_, fun i => ?_⟩
  · refine Polynomial.transcendental _ ?_ ?_
    · rw [Polynomial.natDegree_linear (hq _)]; exact one_ne_zero
    · rw [Polynomial.leadingCoeff_linear (hq _)]; exact mem_nonZeroDivisors_of_ne_zero (hq _)
  · have := hk (e i)
    simp only [map_add, map_mul, map_pow, map_natCast, map_intCast, Polynomial.aeval_X, Function.comp, eq_intCast, add_sub_cancel_right,
      Int.cast_pow, Int.cast_natCast]
    exact this

theorem norm_le_one_of_isIntegral_padicAlgCl (q : ℕ) [Fact q.Prime] (x : PadicAlgCl q) (h : IsIntegral (padicAlgClUnitBall q) x) : ‖x‖ ≤ 1 := by
  have hv : (Valued.v : Valuation (PadicAlgCl q) NNReal).Integers (padicAlgClUnitBall q) :=
    ⟨Subtype.val_injective, fun a => a.2, fun r hr => ⟨⟨r, hr⟩, rfl⟩⟩
  exact hv.mem_of_integral h

theorem exists_embedding_padicAlgCl_integral (E : Type) [Field E] [CharZero E] (hE : #E ≤ ℵ₀) (T : Finset E) :
    ∃ S : Finset ℕ, ∀ (q : ℕ) [Fact q.Prime], q ∉ S → ∃ j : E →+* PadicAlgCl q, ∀ c ∈ T, ‖j c‖ ≤ 1 := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℤ E
  let R := MvPolynomial s ℤ
  let : Algebra R E := (MvPolynomial.aeval (R := ℤ) ((↑) : s → E)).toRingHom.toAlgebra
  have : FaithfulSMul R E := (faithfulSMul_iff_algebraMap_injective _ _).2 hs.1
  have := hs.isAlgebraic
  have : Algebra.IsAlgebraic R E := Algebra.IsAlgebraic.of_ringHom_of_comp_eq hs.1.aevalEquiv (RingHom.id E)
    hs.1.aevalEquiv.surjective Function.injective_id (RingHom.ext fun _ => rfl)
  obtain ⟨a, ha, hT⟩ := Algebra.IsAlgebraic.exists_integral_multiples R T
  obtain ⟨z, hz⟩ : ∃ z : s → ℤ, MvPolynomial.eval z a ≠ 0 := by
    by_contra h
    exact ha (MvPolynomial.funext fun z => by simpa using not_exists.1 h z)
  refine ⟨(MvPolynomial.eval z a).natAbs.primeFactors, fun q _ hq => ?_⟩
  obtain ⟨τ, hτ, hc⟩ := exists_algebraicIndependent_near_int q s ((mk_set_le s).trans hE) z
  have hb : ∀ i, τ i ∈ padicAlgClUnitBall q := fun i => by
    have : τ i = (τ i - z i) + z i := by ring
    rw [this]; exact add_mem (hc i).le (intCast_mem _ _)
  let φ : R →+* padicAlgClUnitBall q := (MvPolynomial.aeval (R := ℤ) fun i => (⟨τ i, hb i⟩ : padicAlgClUnitBall q)).toRingHom
  let : Algebra R (PadicAlgCl q) := (MvPolynomial.aeval (R := ℤ) τ).toRingHom.toAlgebra
  have : FaithfulSMul R (PadicAlgCl q) := (faithfulSMul_iff_algebraMap_injective _ _).2 hτ
  let j : E →ₐ[R] PadicAlgCl q := IsAlgClosed.lift
  have e1 : (algebraMap (padicAlgClUnitBall q) (PadicAlgCl q)).comp φ = algebraMap R (PadicAlgCl q) := by
    refine MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => ?_
    simp [φ, RingHom.algebraMap_toAlgebra]
    rfl
  have e2 : (Ideal.Quotient.mk (padicAlgClOpenUnitBall q)).comp φ =
      (Ideal.Quotient.mk (padicAlgClOpenUnitBall q)).comp ((Int.castRingHom _).comp (MvPolynomial.eval z)) := by
    refine MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq, mem_padicAlgClOpenUnitBall_iff]
    simpa [φ] using hc i
  have n1 : 1 ≤ ‖algebraMap R (PadicAlgCl q) a‖ := by
    by_contra h
    have h1 : Ideal.Quotient.mk (padicAlgClOpenUnitBall q) (φ a) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_padicAlgClOpenUnitBall_iff]
      rw [← e1] at h
      exact not_le.1 h
    have h2 := (RingHom.congr_fun e2 a).symm.trans h1
    simp only [RingHom.comp_apply, eq_intCast, map_intCast] at h2
    rw [CharP.intCast_eq_zero_iff _ q] at h2
    exact hq (Nat.mem_primeFactors.2 ⟨Fact.out, Int.natCast_dvd.1 h2, Int.natAbs_ne_zero.2 hz⟩)
  refine ⟨j.toRingHom, fun c hcT => ?_⟩
  have h3 := norm_le_one_of_isIntegral_padicAlgCl q _ ((hT c hcT).map_of_comp_eq φ j.toRingHom (by rw [e1]; exact j.comp_algebraMap.symm))
  have h4 : j.toRingHom (a • c) = algebraMap R _ a * j.toRingHom c := by
    rw [Algebra.smul_def, map_mul]; congr 1; exact j.commutes a
  rw [h4, norm_mul] at h3
  nlinarith [norm_nonneg (j.toRingHom c)]

theorem exists_galois_near_one_compat_pow (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (hF : IsFinitelyGeneratedField F) (q : ℕ) [Fact q.Prime]
    (J : Ω →+* PadicAlgCl q) (U : Set (Ω ≃ₐ[F] Ω)) (hU : U ∈ nhds 1) (σ : PadicAlgCl q ≃ₐ[ℚ_[q]] PadicAlgCl q) :
    ∃ s ∈ U, ∃ n, 1 ≤ n ∧ ∀ x, J (s x) = (σ ^ n) (J x) := by
  obtain ⟨t, ht⟩ := hF
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff F Ω U).1 hU
  let b := Module.finBasis F E
  obtain ⟨n, hn, h⟩ := exists_pow_fixes_finite_set q σ ((fun c => J (algebraMap F Ω c)) '' (t : Set F) ∪ Set.range fun i => J (b i))
    ((t.finite_toSet.image _).union (Set.finite_range _))
  let : Algebra Ω (PadicAlgCl q) := J.toAlgebra
  let : Algebra F (PadicAlgCl q) := (J.comp (algebraMap F Ω)).toAlgebra
  have : IsScalarTower F Ω (PadicAlgCl q) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have e : (σ ^ n).toRingEquiv.toRingHom.comp (J.comp (algebraMap F Ω)) = J.comp (algebraMap F Ω) :=
    RingHom.eq_of_eqOn_of_field_closure_eq_top ht fun c hc => h _ (Or.inl ⟨c, hc, rfl⟩)
  let φ : PadicAlgCl q →ₐ[F] PadicAlgCl q := { (σ ^ n).toRingEquiv.toRingHom with commutes' := RingHom.congr_fun e }
  have hs : ∀ x, J (φ.restrictNormal' Ω x) = (σ ^ n) (J x) := φ.restrictNormal_commutes Ω
  refine ⟨φ.restrictNormal' Ω, hEU ?_, n, hn, hs⟩
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  have : (φ.restrictNormal' Ω).toLinearMap.comp E.val.toLinearMap = E.val.toLinearMap :=
    b.ext fun i => J.injective ((hs _).trans (h _ (Or.inr ⟨i, rfl⟩)))
  exact LinearMap.congr_fun this ⟨x, hx⟩

def FB' : Prop := ∀ (F Ω : Type) [Field F] [CharZero F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω],
  (∃ s : Finset F, Subfield.closure (s : Set F) = ⊤) →
  (∀ (q : ℕ) [Fact q.Prime] (j : algebraicClosure F Ω →+* PadicAlgCl q) (U : Set (Ω ≃ₐ[F] Ω)), U ∈ nhds 1 → ∃ s ∈ U, ∃ n, Fr F j n s) ∧
  ∀ T : Finset (algebraicClosure F Ω), ∃ S : Finset ℕ, ∀ (q : ℕ) [Fact q.Prime], q ∉ S →
    ∃ j : algebraicClosure F Ω →+* PadicAlgCl q, ∀ c ∈ T, ‖j c‖ ≤ 1
theorem FB_prime_iff_FB : FB' ↔ FrobeniusElementsExist₂ := by
  simp only [FB', FrobeniusElementsExist₂, ForallFieldExtensions₂, IsFinitelyGeneratedField, Filter.frequently_iff]
example : FB' ↔ FrobeniusElementsExist₂ := FB_prime_iff_FB

theorem fb : FrobeniusElementsExist₂ := by
  refine FB_prime_iff_FB.1 fun F Ω _ _ _ _ _ hF => ⟨fun q _ j U hU => ?_, fun T => ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_frobenius_padicAlgCl q
    let i : Ω →+* algebraicClosure F Ω := (RingHom.id Ω).codRestrict _ fun x =>
      mem_algebraicClosure_iff.2 (Algebra.IsAlgebraic.isAlgebraic x)
    obtain ⟨s, hs, n, hn, h⟩ := exists_galois_near_one_compat_pow F Ω hF q (j.comp i) U hU σ
    refine ⟨s, hs, n, hn, fun x y hy => ?_⟩
    have e : j y = (σ ^ n) (j x) := by
      have := h x
      rw [← hy] at this
      exact this
    rw [e]
    exact ⟨norm_algEquiv_padicAlgCl q _ _, norm_frobenius_pow_sub_lt_one q σ hσ n _⟩
  · have : CharZero (algebraicClosure F Ω) := charZero_of_injective_algebraMap (algebraMap F _).injective
    refine exists_embedding_padicAlgCl_integral _ ?_ T
    obtain ⟨t, ht⟩ := hF
    have h1 := Subfield.cardinalMk_closure_le_max (t : Set F)
    rw [ht] at h1
    have h2 : #F ≤ ℵ₀ := (mk_congr Subfield.topEquiv.toEquiv).symm.trans_le
      (h1.trans (max_le (finset_card_lt_aleph0 t).le le_rfl))
    exact (Algebra.IsAlgebraic.cardinalMk_le_max F _).trans (max_le h2 le_rfl)

theorem rat_fg_and_isAlgClosure : IsFinitelyGeneratedField ℚ ∧ IsAlgClosure ℚ (AlgebraicClosure ℚ) :=
  ⟨⟨∅, Subsingleton.elim _ _⟩, AlgebraicClosure.instIsAlgClosure ℚ⟩
end FinitelyGeneratedFields
end ProPGrothendieck
