import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.PowerValueStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative WithZero Module Submodule
open IntermediateField algebraAdjoinAdjoin IsDedekindDomain HeightOneSpectrum nonZeroDivisors Polynomial
theorem exists_pow_mul_le_exp {x y : WithZero (Multiplicative ℤ)} (h : x < 1) (d : ℤ) : ∃ n : ℕ, x ^ n * y ≤ exp d := by
  by_cases x0 : x = 0
  · exact ⟨1, by simp [x0]⟩
  by_cases y0 : y = 0
  · exact ⟨1, by simp [y0]⟩
  rw [← exp_log x0, ← exp_zero, exp_lt_exp] at h
  refine ⟨(log y - d).toNat, ?_⟩
  rw [← exp_log x0, ← exp_nsmul, ← exp_log y0, ← exp_add, exp_le_exp, log_exp, nsmul_eq_mul]
  nlinarith [Int.self_le_toNat (log y - d), Int.natCast_nonneg (log y - d).toNat]
section
variable {k L B : Type} [Field k] [Field L] [Algebra k L] [CommRing B] [IsDedekindDomain B] [Algebra B L] [IsFractionRing B L]
theorem exists_valuation_sub_algebraMap_lt_one₄ [IsAlgClosed k] [Algebra k B] [IsScalarTower k B L] [Algebra.FiniteType k B] (x : HeightOneSpectrum B) (a : L) (h : x.valuation L a ≤ 1) : ∃ c : k, x.valuation L (a - algebraMap k L c) < 1 := by
  obtain ⟨r, s, hs, rfl⟩ := (valuationSubringAtPrime_eq_valuationSubring x).ge h
  have := x.isMaximal
  let _ := Ideal.Quotient.field x.asIdeal
  have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ x.asIdeal)
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := B ⧸ x.asIdeal)).2 (Ideal.Quotient.mk _ r / Ideal.Quotient.mk _ s)
  have e := (x.valuation_eq_one_iff_notMem (K := L)).2 hs
  have s0 : algebraMap B L s ≠ 0 := fun c => by simp [c] at e
  refine ⟨c, ?_⟩
  rw [show algebraMap B L r * (algebraMap B L s)⁻¹ - algebraMap k L c = algebraMap B L (r - algebraMap k B c * s) / algebraMap B L s by
    rw [map_sub, map_mul, ← IsScalarTower.algebraMap_apply]; field_simp, map_div₀, e, div_one]
  refine (x.valuation_lt_one_iff_mem _).2 ?_
  rw [← Ideal.Quotient.eq, map_mul, Ideal.Quotient.mk_algebraMap, hc, div_mul_cancel₀ _ (Ideal.Quotient.eq_zero_iff_mem.not.2 hs)]
theorem exists_eq_valuationSubring_heightOneSpectrum (O : ValuationSubring L) (h1 : O ≠ ⊤) (b : ∀ r, algebraMap B L r ∈ O) : ∃ x : HeightOneSpectrum B, O = (x.valuation L).valuationSubring := by
  let P := (IsLocalRing.maximalIdeal O).comap ((algebraMap B L).codRestrict O b)
  have iv : ∀ r s : B, s ∉ P → algebraMap B L r * (algebraMap B L s)⁻¹ ∈ O := fun r s h => mul_mem (b r) ((O.valuation_le_one_iff _).1 (by
    rw [map_inv₀, (O.valuation_eq_one_iff ⟨_, b s⟩).1 (not_not.1 h), inv_one]))
  let x : HeightOneSpectrum B := ⟨P, Ideal.comap_isPrime _ _, fun e => h1 (eq_top_iff.2 fun z _ => by
    obtain ⟨r, s, u, rfl⟩ := IsFractionRing.div_surjective B z
    exact div_eq_mul_inv (algebraMap B L r) _ ▸ iv r s (e ▸ nonZeroDivisors.ne_zero u))⟩
  exact ⟨x, (ValuationSubring.eq_of_le_of_ne_top _ (by rintro _ ⟨r, s, u, rfl⟩; exact iv r s u) h1).symm.trans (valuationSubringAtPrime_eq_valuationSubring x)⟩
theorem exists_valuation_eq_exp_and_le (D : HeightOneSpectrum B →₀ ℤ) (x : HeightOneSpectrum B) : ∃ a, x.valuation L a = exp (D x) ∧ ∀ y : HeightOneSpectrum B, y.valuation L a ≤ exp (D y) := by
  classical
  obtain ⟨a, ha⟩ := x.valuation_surjective L (exp (D x))
  choose! r r1 r2 using fun (y : HeightOneSpectrum B) (h : y ≠ x) => SetLike.not_le_iff_exists.1 fun c => h (HeightOneSpectrum.ext (y.isMaximal.eq_of_le x.isPrime.ne_top c))
  choose! n hn using fun y h => exists_pow_mul_le_exp (y := y.valuation L a) ((y.valuation_lt_one_iff_mem (K := L) _).2 (r1 y h)) (D y)
  let S := ((Support.finite B a).toFinset ∪ D.support).erase x
  have e : x.valuation L (algebraMap B L (∏ y ∈ S, r y ^ n y) * a) = exp (D x) := by
    rw [map_mul, map_prod, map_prod, Finset.prod_eq_one fun y h => by rw [map_pow, map_pow, x.valuation_eq_one_iff_notMem.2 (r2 y (Finset.ne_of_mem_erase h)), one_pow], one_mul, ha]
  refine ⟨_, e, fun y => ?_⟩
  by_cases c : y = x
  · exact c ▸ e.le
  by_cases m : y ∈ S
  · rw [← Finset.prod_erase_mul _ _ m, map_mul (algebraMap B L), mul_assoc, map_mul, map_mul, map_pow, map_pow]
    exact (mul_le_of_le_one_left' (y.valuation_le_one _)).trans (hn y c)
  · simp only [S, Finset.mem_erase, Finset.mem_union, Set.Finite.mem_toFinset, Finsupp.mem_support_iff, not_and, not_or, not_not] at m
    rw [map_mul, (m c).2]
    exact mul_le_one' (y.valuation_le_one _) (not_lt.1 (m c).1)
theorem exists_integral_basis_valuation_le_one_iff (A K : Type) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Field K] [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [Algebra A B]
    [IsScalarTower A B L] [IsIntegralClosure B A L] [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    ∃ (m : ℕ) (b : Basis (Fin m) K L), ∀ a, (∀ x : HeightOneSpectrum B, x.valuation L a ≤ 1) ↔ ∀ i, ∃ r, algebraMap A K r = b.repr a i := by
  have : IsTorsionFree A L := .trans_faithfulSMul A K L
  have := IsIntegralClosure.finite A K L B
  have := IsIntegralClosure.module_free A K L B
  have := IsIntegralClosure.isLocalization A K L B
  refine ⟨_, (finBasis A B).localizationLocalization K A⁰ L, fun a => ⟨fun h i => ?_, fun h x => ?_⟩⟩
  · obtain ⟨r, rfl⟩ := mem_integers_of_valuation_le_one L a h
    exact ⟨_, (Basis.localizationLocalization_repr_algebraMap ..).symm⟩
  · rw [← ((finBasis A B).localizationLocalization K A⁰ L).sum_repr a]
    refine Valuation.map_sum_le _ fun i _ => ?_
    obtain ⟨r, e⟩ := h i
    rw [Basis.localizationLocalization_apply, ← e, algebraMap_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply A B L, ← map_mul]
    exact x.valuation_le_one _
end
theorem chartOfFinitePlaces_holds : ChartOfFinitePlaces := by
  intro k L _ _ _ _ t ht _ _
  let A := Algebra.adjoin k {t}
  have : IsPrincipalIdealRing A := .of_surjective _ (Polynomial.algEquivOfTranscendental k t ht).surjective
  let B := integralClosure A L
  have := IsIntegralClosure.isDedekindDomain A k⟮t⟯ L B
  have := IsIntegralClosure.isFractionRing_of_finite_extension A k⟮t⟯ L B
  have := IsIntegralClosure.finite A k⟮t⟯ L B
  have : Algebra.FiniteType k A := Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton t)
  have : Algebra.FiniteType k B := .trans (S := A) inferInstance inferInstance
  obtain ⟨m, b, hb⟩ := exists_integral_basis_valuation_le_one_iff (L := L) (B := B) A k⟮t⟯
  refine ⟨_, fun x : HeightOneSpectrum B => x.valuation L, m, b, exists_valuation_sub_algebraMap_lt_one₄, fun a => (hb a).trans (forall_congr' fun i => ⟨fun ⟨r, e⟩ => e ▸ r.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩),
    fun x a h => x.valuation_le_one (algebraMap A B ⟨a, h⟩), fun O h1 h2 h3 => exists_eq_valuationSubring_heightOneSpectrum O h1 fun r => ?_, fun a h => ((Support.finite B a).union (Support.finite B a⁻¹)).subset fun x u => ?_, ?_, exists_valuation_eq_exp_and_le⟩
  · have a : ∀ a : A, a.1 ∈ O := fun a => Algebra.adjoin_induction (by rintro _ rfl; exact h3) h2 (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) a.2
    obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (r.2.map_of_comp_eq (T := O) ((algebraMap A L).codRestrict O a) (.id L) rfl)
    exact (show y.1 = algebraMap B L r from e) ▸ y.2
  · exact (lt_or_gt_of_ne u).symm.imp_right fun c => show 1 < x.valuation L a⁻¹ by rw [map_inv₀]; exact one_lt_inv_iff₀.2 ⟨by simpa [zero_lt_iff], c⟩
  · let s : A := ⟨t, Algebra.self_mem_adjoin_singleton k t⟩
    obtain ⟨M, m1, m2⟩ := exists_max_ideal_of_mem_nonunits (a := algebraMap A B s) fun u => not_isUnit_X (R := k) ((isUnit_map_iff (Polynomial.algEquivOfTranscendental k t ht) _).1 (by
      simpa using (isUnit_map_iff (algebraMap A B) s).1 u))
    exact ⟨⟨M, m1.isPrime, fun e => ht ((show t = 0 from congrArg Subtype.val (e.le m2)) ▸ isAlgebraic_zero)⟩, (valuation_lt_one_iff_mem _ (algebraMap A B s)).2 m2⟩
end ProPGrothendieck.MarkedExtensions₂
