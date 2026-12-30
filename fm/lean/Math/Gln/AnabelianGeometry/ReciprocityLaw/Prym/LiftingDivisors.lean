import Gln.AnabelianGeometry.ReciprocityLaw.Prym.LiftingParts

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting.Divisors
open Module Polynomial

theorem ordProj_dvd {p M N : ℕ} (hp : p.Prime) (h : M ∣ N) (h' : ¬ M ∣ N / p) :
    p ^ N.factorization p ∣ M := by
  obtain ⟨k, rfl⟩ := h
  have hk : ¬ p ∣ k := fun hk => h' ⟨k / p, Nat.mul_div_assoc M hk⟩
  exact ((hp.coprime_iff_not_dvd.2 hk).pow_left _).dvd_of_dvd_mul_right (Nat.ordProj_dvd _ p)

theorem not_dvd_div {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0) (h : p ∣ N) : ¬ N ∣ N / p :=
  Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd hN.bot_lt h) hp.pos)
    (Nat.div_lt_self hN.bot_lt hp.one_lt)

theorem even_totient {p M N : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hN : N ≠ 0) (hpN : p ∣ N) (h : M ∣ N)
    (h' : ¬ M ∣ N / p) : Even M.totient :=
  Nat.totient_even <| (hp.two_le.lt_of_ne' h2).trans_le <|
    Nat.le_of_dvd (Nat.pos_of_dvd_of_pos h hN.bot_lt) <|
      (Nat.dvd_ordProj_of_dvd hN hp hpN).trans (ordProj_dvd hp h h')

variable {K : Type} [Field K]

theorem exists_primitiveRoot_pow_eq {ζ ξ : K} {k M : ℕ} [NeZero (k * M)]
    (hζ : IsPrimitiveRoot ζ (k * M)) (hξ : IsPrimitiveRoot ξ M) :
    ∃ ζ', IsPrimitiveRoot ζ' (k * M) ∧ ζ' ^ k = ξ := by
  have : NeZero M := ⟨right_ne_zero_of_mul (NeZero.ne (k * M))⟩
  have hk := hζ.pow (NeZero.pos _) rfl
  obtain ⟨i, -, hi, rfl⟩ := hk.isPrimitiveRoot_iff.1 hξ
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective (dvd_mul_left M k) (ZMod.unitOfCoprime i hi)
  refine ⟨_, hζ.pow_of_coprime _ (ZMod.val_coe_unit_coprime u), ?_⟩
  rw [pow_right_comm]
  refine pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).1 ?_) hk.pow_eq_one
  rw [ZMod.natCast_val]
  exact congrArg Units.val hu

variable [CharZero K]

theorem irreducible_cyclotomic {M N : ℕ} (h : Irreducible (cyclotomic N K)) (hM : M ∣ N) :
    Irreducible (cyclotomic M K) := by
  have : NeZero N := ⟨ne_zero_of_irreducible_cyclotomic h⟩
  obtain ⟨k, rfl⟩ := exists_eq_mul_left_of_dvd hM
  have : NeZero M := ⟨right_ne_zero_of_mul (NeZero.ne (k * M))⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (k * M)
  have root (n : ℕ) [NeZero n] (x : AlgebraicClosure K) :
      aeval x (cyclotomic n K) = 0 ↔ IsPrimitiveRoot x n := by
    rw [← isRoot_cyclotomic_iff, ← eval_map_algebraMap, map_cyclotomic, IsRoot]
  obtain ⟨Q, hQ⟩ := minpoly.dvd K _ ((root M _).2 (hζ.pow (NeZero.pos _) rfl))
  have conjugate : cyclotomic (k * M) K ∣ expand K k (minpoly K (ζ ^ k)) := by
    rw [hζ.minpoly_eq_cyclotomic_of_irreducible h]
    exact minpoly.dvd K _ (by rw [expand_aeval, minpoly.aeval])
  suffices IsUnit Q by
    rw [hQ, irreducible_mul_isUnit this]
    exact minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  by_contra unit
  obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) Q
    (mt isUnit_iff_degree_eq_zero.2 unit)
  obtain ⟨ζ', hζ', rfl⟩ :=
    exists_primitiveRoot_pow_eq hζ ((root M ξ).1 (by rw [hQ, map_mul, hξ, mul_zero]))
  have zero := aeval_eq_zero_of_dvd_aeval_eq_zero conjugate ((root _ _).2 hζ')
  rw [expand_aeval] at zero
  exact (aeval_ne_zero_of_isCoprime (hQ ▸ separable_cyclotomic M K).isCoprime (ζ' ^ k)).elim
    (· zero) (· hξ)

theorem isCoprime_X_pow_sub_one {M q : ℕ} (h : ¬ M ∣ q) :
    IsCoprime (cyclotomic M ℚ) (X ^ q - 1) := by
  have hq : q ≠ 0 := fun hq => h (hq ▸ dvd_zero M)
  rw [← prod_cyclotomic_eq_X_pow_sub_one hq.bot_lt]
  exact .prod_right fun i hi => cyclotomic.isCoprime_rat fun e => h (e ▸ Nat.dvd_of_mem_divisors hi)

theorem range_pow_sub_one {V : Type} [AddCommGroup V] [Module K V] {A : End K V} {q N : ℕ}
    (hN : N ≠ 0) (hq : q ∣ N) (hA : A ^ N = 1) : LinearMap.range (A ^ q - 1) =
      LinearMap.ker (ratEval A (∏ M ∈ N.divisors \ q.divisors, cyclotomic M ℚ)) := by
  have product := X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℚ hq hN
  generalize ∏ M ∈ N.divisors \ q.divisors, cyclotomic M ℚ = Q at product
  obtain ⟨a, b, hab⟩ : IsCoprime (X ^ q - 1) Q :=
    Separable.isCoprime (product ▸ X_pow_sub_one_separable_iff.2 (Nat.cast_ne_zero.2 hN))
  rw [mul_comm] at product hab
  refine le_antisymm ?_ fun v (hv : _ = _) => ⟨ratEval A a v, ?_⟩
  · rintro _ ⟨v, rfl⟩
    simpa [hA] using congrArg (ratEval A · v) product
  · simpa [hv] using congrArg (ratEval A · v) hab

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting.Divisors
