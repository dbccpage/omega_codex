import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.SubnormalStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
section
variable {O : Type} [CommRing O]
theorem exists_one_add_pow_eq_add_sq_mul₂ (t : O) (m : ℕ) : ∃ w, (1 + t) ^ m = 1 + m * t + t ^ 2 * w := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih => exact ih.elim fun w e => ⟨w * (1 + t) + m, by rw [pow_succ, e]; push_cast; ring⟩
theorem exists_one_add_mul_pow_pow_eq (l K j : ℕ) (x : O) : ∃ w, (1 + (l : O) ^ (K + 1) * x) ^ l ^ j = 1 + (l : O) ^ (K + 1 + j) * (x * (1 + (l : O) ^ K * w)) := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨w, e⟩ := ih
    obtain ⟨v, f⟩ := exists_one_add_pow_eq_add_sq_mul₂ ((l : O) ^ (K + 1 + j) * (x * (1 + (l : O) ^ K * w))) l
    exact ⟨w + (1 + (l : O) ^ K * w) ^ 2 * (l : O) ^ j * x * v, by rw [pow_succ l j, pow_mul, e, f]; ring⟩
theorem exists_prod_one_add_mul_pow_eq {ι : Type} (q : O) (θ : ι → O) (c : ι → ℕ) (s : Finset ι) : ∃ w, ∏ i ∈ s, (1 + q * θ i) ^ c i = 1 + q * (∑ i ∈ s, c i * θ i + q * w) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s n ih =>
    obtain ⟨w, e⟩ := ih
    obtain ⟨v, f⟩ := exists_one_add_pow_eq_add_sq_mul₂ (q * θ i) (c i)
    exact ⟨w + θ i ^ 2 * v + (c i * θ i + q * θ i ^ 2 * v) * (∑ i ∈ s, c i * θ i + q * w), by rw [Finset.prod_insert n, Finset.sum_insert n, e, f]; ring⟩
theorem dvd_of_prod_principal_units_eq_pow [IsDomain O] [CharZero O] {l : ℕ} (hl : l.Prime) [Finite (O ⧸ Ideal.span {(l : O)})] {ι : Type} [Fintype ι] (i₀ : ι) (θ : ι → O) (t : ℕ)
    (cl : ∀ c : ι → ℕ, (l : O) ^ (t + 1) ∣ ∑ i, c i * θ i → ∀ i, l ∣ c i) : (∃ n, ∀ z : O, z ^ l ^ (n + 1) = 1 → z ^ l ^ n = 1) ∧ (∀ w : O, 1 + l * w ≠ 0) ∧
    ∀ e, ∃ n, ∀ (c : ι → ℕ) (y : O), (∏ i, (1 + (l : O) ^ (t + 2) * θ i) ^ c i) ^ l ^ e = y ^ l ^ n → ∀ i, l ∣ c i := by
  have l0 : (l : O) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  have nu : ∀ w : O, 1 + l * w ≠ 0 := fun w o => hl.not_dvd_one (cl (fun _ => 1) ((IsUnit.of_mul_eq_one (-w) (by linear_combination -o)).pow _).dvd i₀)
  obtain ⟨s, hs⟩ : ∃ s, ∀ (y : O) n j, (l : O) ∣ y ^ l ^ n - 1 → (l : O) ^ (j + 1) ∣ (y ^ l ^ s) ^ l ^ j - 1 := ⟨Nat.card (O ⧸ Ideal.span {(l : O)}), fun y n j h => by
    suffices q : (l : O) ∣ y ^ l ^ Nat.card (O ⧸ Ideal.span {(l : O)}) - 1 by simpa only [one_pow] using dvd_sub_pow_of_dvd_sub q j
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_pow, map_one] at h ⊢
    obtain ⟨i, -, e⟩ := (Nat.dvd_prime_pow hl).1 (orderOf_dvd_of_pow_eq_one h)
    exact orderOf_dvd_iff_pow_eq_one.1 (e.dvd.trans (pow_dvd_pow l ((Nat.lt_pow_self hl.one_lt).le.trans (e.ge.trans orderOf_le_card))))⟩
  refine ⟨⟨s + 1, fun z h => ?_⟩, nu, fun e => ⟨s + (t + 2 + e + t), fun c y h => cl c ?_⟩⟩
  · obtain ⟨x, a⟩ := hs z _ 1 (by rw [h, sub_self]; exact dvd_zero _)
    rw [← pow_mul, ← pow_add, sub_eq_iff_eq_add'] at a
    obtain ⟨w, b⟩ := exists_one_add_mul_pow_pow_eq l 1 1 x
    rw [← a, ← pow_mul, ← pow_add, h, left_eq_add, pow_one] at b
    rw [a, (mul_eq_zero.1 ((mul_eq_zero.1 b).resolve_left (pow_ne_zero _ l0))).resolve_right (nu w), mul_zero, add_zero]
  · obtain ⟨w, a⟩ := exists_prod_one_add_mul_pow_eq ((l : O) ^ (t + 2)) θ c Finset.univ
    obtain ⟨v, b⟩ := exists_one_add_mul_pow_pow_eq l (t + 1) e (∑ i, c i * θ i + (l : O) ^ (t + 2) * w)
    rw [← a, h, ← sub_eq_iff_eq_add'] at b
    have := hs y _ (t + 2 + e + t) (b ▸ (dvd_pow_self _ (by omega)).mul_right _)
    rw [← pow_mul, ← pow_add, b, add_assoc _ t 1, pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ l0)] at this
    convert this.sub (dvd_mul_right _ (l * w + (∑ i, c i * θ i + (l : O) ^ (t + 2) * w) * v)) using 1
    ring
end
theorem exists_conjugates_independent_mod_powers {l : ℕ} [hl : Fact l.Prime] (R K k M : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [CharZero R] [Field K] [Algebra R K] [IsFractionRing R K]
    (f : R →+* ZMod l) (hf : RingHom.ker f = Ideal.span {(l : R)}) [Field k] [Field M] [Algebra k M] [FiniteDimensional k M] [IsGalois k M] (e : k ≃+* K) :
    (∃ n, ∀ z : M, ¬ IsPrimitiveRoot z (l ^ n)) ∧ ∃ a : M, a ≠ 0 ∧ ∀ e, ∃ n, ∀ (c : (M ≃ₐ[k] M) → ℕ) (y : M), (∏ σ, σ a ^ c σ) ^ l ^ e = y ^ l ^ n → ∀ σ, l ∣ c σ := by
  classical
  let _ := (e.symm.toRingHom.comp (algebraMap R K)).toAlgebra
  let _ := ((algebraMap k M).comp (algebraMap R k)).toAlgebra
  have : IsScalarTower R k M := .of_algebraMap_eq fun _ => rfl
  have : IsFractionRing R k := IsLocalization.isLocalization_of_algEquiv _ (AlgEquiv.ofRingEquiv (f := e.symm) fun _ => rfl)
  have ik := IsFractionRing.injective R k
  have : CharZero k := charZero_of_injective_algebraMap ik
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have := IsIntegralClosure.finite R k M (integralClosure R M)
  have pr : Prime (l : R) := (Ideal.span_singleton_prime (Nat.cast_ne_zero.2 hl.out.ne_zero)).1 (hf ▸ RingHom.ker_isPrime f)
  have : Finite (integralClosure R M ⧸ Ideal.span {(l : integralClosure R M)}) := by
    have := Finite.of_injective _ (RingHom.kerLift_injective f)
    have := Module.Finite.of_restrictScalars_finite R (R ⧸ RingHom.ker f) (integralClosure R M ⧸ (RingHom.ker f).map (algebraMap R (integralClosure R M)))
    have := Module.finite_of_finite (R ⧸ RingHom.ker f) (M := integralClosure R M ⧸ (RingHom.ker f).map (algebraMap R (integralClosure R M)))
    rwa [hf, Ideal.map_span, Set.image_singleton, map_natCast] at this
  let b := IsGalois.normalBasis k M
  obtain ⟨r, r0, hr⟩ := ((IsFractionRing.isAlgebraic_iff R k M).2 (Algebra.IsAlgebraic.isAlgebraic (b 1))).exists_integral_multiple
  let θ : (M ≃ₐ[k] M) → integralClosure R M := fun σ => ⟨σ (r • b 1), hr.map (σ.restrictScalars R).toAlgHom⟩
  have hθ : ∀ σ, (θ σ).1 = algebraMap R k r • b σ := fun σ => by
    rw [IsGalois.normalBasis_apply σ, algebraMap_smul]
    exact (σ.restrictScalars R).toLinearMap.map_smul r _
  let g := fun σ => (b.coord σ).restrictScalars R ∘ₗ (integralClosure R M).val.toLinearMap
  obtain ⟨d, d0, hd⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors R) (Submodule.fg_iSup (fun σ => (⊤ : Submodule R _).map (g σ)) fun σ => Module.Finite.fg_top.map _)
  obtain ⟨t, u, n, q⟩ := WfDvdMonoid.max_power_factor' (mul_ne_zero (nonZeroDivisors.ne_zero d0) r0) pr.not_isUnit
  obtain ⟨⟨s, h1⟩, h2, h3⟩ := dvd_of_prod_principal_units_eq_pow hl.out 1 θ t fun c ⟨z, hz⟩ σ => by
    obtain ⟨x, hx⟩ := hd _ (Submodule.mem_iSup_of_mem σ ⟨z, trivial, rfl⟩)
    have a : g σ (∑ i, c i * θ i) = r • (c σ : k) := by
      simp only [← nsmul_eq_mul, map_sum, map_nsmul]
      rw [Finset.sum_eq_single σ (fun i _ o => by simp [g, hθ, o]) (by simp)]
      simp [g, hθ]
    rw [hz, ← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, Algebra.smul_def] at a
    have : (l : R) ^ t * (l * x) = l ^ t * (u * c σ) := ik (by
      rw [← mul_assoc _ u, ← q]
      simp only [map_mul, map_pow, map_natCast, hx, Algebra.smul_def]
      push_cast at a
      linear_combination algebraMap R k d * a)
    have := (pr.dvd_or_dvd ⟨x, (mul_left_cancel₀ (pow_ne_zero _ pr.ne_zero) this).symm⟩).resolve_left n
    rwa [← Ideal.mem_span_singleton, ← hf, RingHom.mem_ker, map_natCast, ZMod.natCast_eq_zero_iff] at this
  refine ⟨⟨s + 1, fun z h => ?_⟩, 1 + (l : M) ^ (t + 2) * r • b 1, fun o => h2 ((l : _) ^ (t + 1) * θ 1) (Subtype.ext (by simpa [θ, pow_succ' (l : M) (t + 1), mul_assoc] using o)),
    fun j => (h3 j).imp fun m H c y h => ?_⟩
  · exact h.pow_ne_one_of_pos_of_lt (pow_ne_zero _ hl.out.ne_zero) (Nat.pow_lt_pow_succ hl.out.one_lt) (congrArg Subtype.val
      (h1 ⟨z, .of_pow (pow_pos hl.out.pos _) (h.pow_eq_one ▸ isIntegral_one)⟩ (Subtype.ext h.pow_eq_one)))
  · replace h : ((∏ i, (1 + (l : integralClosure R M) ^ (t + 2) * θ i) ^ c i) ^ l ^ j).1 = y ^ l ^ m := by
      rw [← h]
      simp only [SubmonoidClass.coe_pow, SubmonoidClass.coe_finsetProd, map_add, map_mul, map_pow, map_one, map_natCast]
      rfl
    exact H c ⟨y, .of_pow (pow_pos hl.out.pos _) (h ▸ Subtype.property _)⟩ (Subtype.ext h)
theorem k0a_holds : K0a := by
  rintro l _ k M _ _ _ _ _ (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩)
  · exact exists_conjugates_independent_mod_powers ℤ ℚ k M _ (ZMod.ker_intCastRingHom l) e
  · exact exists_conjugates_independent_mod_powers ℤ_[l] ℚ_[l] k M _ (PadicInt.ker_toZMod.trans PadicInt.maximalIdeal_eq_span_p) e
end ProPGrothendieck.Birational₂
