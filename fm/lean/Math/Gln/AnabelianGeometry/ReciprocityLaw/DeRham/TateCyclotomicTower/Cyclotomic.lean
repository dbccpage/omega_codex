import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Tate
open Finset Filter Topology IntermediateField
open Polynomial hiding cyclotomic cyclotomic_one cyclotomic_ne_zero

theorem norm_sub_le_of_le {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y : E}
    {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {ζ ξ : PadicAlgCl p}

variable (p) in
theorem one_lt_prime : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt

theorem norm_rootOfUnity (hζ : ζ ^ p ^ n = 1) : ‖ζ‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (NeZero.ne (p ^ n))).1 (by rw [← norm_pow, hζ, norm_one])

theorem exists_isPrimitiveRoot (hζ : ζ ^ p ^ n = 1) (h : ζ ≠ 1) :
    ∃ m, IsPrimitiveRoot ζ (p ^ (m + 1)) := by
  obtain ⟨_ | m, -, hm⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one hζ)
  · exact absurd (orderOf_eq_one_iff.1 hm) h
  · exact ⟨m, hm ▸ IsPrimitiveRoot.orderOf ζ⟩

theorem norm_sub_one_le (hζ : IsPrimitiveRoot ζ (p ^ n)) (hξ : ξ ^ p ^ n = 1) :
    ‖ξ - 1‖ ≤ ‖ζ - 1‖ := by
  obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ
  rw [← geom_sum_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) <|
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
      simp [norm_rootOfUnity hζ.1]

theorem norm_sub_one_pow_totient (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    ‖ζ - 1‖ ^ (p ^ (n + 1)).totient = (p : ℝ)⁻¹ := by
  rw [← Padic.norm_p, ← norm_algebraMap' (PadicAlgCl p) (p : ℚ_[p]), map_natCast,
    ← eval_one_cyclotomic_prime_pow (R := PadicAlgCl p) (p := p) n,
    cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, norm_prod, ← hζ.card_primitiveRoots]
  refine (prod_eq_pow_card fun ξ hξ => ?_).symm
  have hξ := isPrimitiveRoot_of_mem_primitiveRoots hξ
  simpa [norm_sub_rev] using (norm_sub_one_le hζ hξ.1).antisymm (norm_sub_one_le hξ hζ.1)

theorem le_norm_sub_one_pow (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) {i : ℕ}
    (hi : i ≤ (p ^ (n + 1)).totient) : (p : ℝ)⁻¹ ≤ ‖ζ - 1‖ ^ i :=
  (norm_sub_one_pow_totient hζ).ge.trans <| pow_le_pow_of_le_one (norm_nonneg _)
    (norm_sub_le_of_le (norm_rootOfUnity hζ.1).le norm_one.le) hi

theorem le_norm_sub_rootOfUnity (hζ : ζ ^ p ^ n = 1) (hξ : ξ ^ p ^ n = 1) (h : ξ ≠ ζ) :
    (p : ℝ)⁻¹ ≤ ‖ξ - ζ‖ := by
  have h0 : ζ ≠ 0 := by simp [← norm_pos_iff, norm_rootOfUnity hζ]
  obtain ⟨m, hm⟩ := exists_isPrimitiveRoot (ζ := ξ / ζ) (n := n) (by simp [div_pow, hζ, hξ])
    (div_ne_one_of_ne h)
  simpa [div_sub_one h0, norm_rootOfUnity hζ] using
    le_norm_sub_one_pow hm (i := 1) (Nat.totient_pos.2 (NeZero.pos _))

theorem norm_coeff_le (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) {P : ℚ_[p][X]}
    (hP : P.natDegree < (p ^ (n + 1)).totient) (i : ℕ) : ‖P.coeff i‖ ≤ p * ‖aeval (ζ - 1) P‖ := by
  have hp1 := one_lt_prime p
  by_cases hi : i ∈ P.support
  swap
  · rw [notMem_support_iff.1 hi, norm_zero]
    positivity
  have hlt (k) (hk : k ∈ P.support) := (le_natDegree_of_mem_supp k hk).trans_lt hP
  have hnorm (k) (hk : k ∈ P.support) : ‖P.coeff k • (ζ - 1) ^ k‖ ^ (p ^ (n + 1)).totient =
      (p : ℝ) ^ (-(P.coeff k).valuation * (p ^ (n + 1)).totient - k) := by
    rw [norm_smul, mul_pow, norm_pow, pow_right_comm, norm_sub_one_pow_totient hζ,
      Padic.norm_eq_zpow_neg_valuation (mem_support_iff.1 hk), zpow_sub₀ (by positivity), zpow_mul,
      zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]
  have hsum : aeval (ζ - 1) P = ∑ k ∈ P.support, P.coeff k • (ζ - 1) ^ k := by
    simp [aeval_def, eval₂_eq_sum, Polynomial.sum, Algebra.smul_def]
  rw [← inv_mul_le_iff₀ (by positivity), hsum,
    IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨i, hi⟩]
  · refine le_sup'_of_le _ hi ?_
    rw [norm_smul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_norm_sub_one_pow hζ (hlt i hi).le) (norm_nonneg _)
  · refine fun k hk l hl hkl h => hkl (Nat.ModEq.eq_of_lt_of_lt ?_ (hlt k hk) (hlt l hl))
    have := hnorm k hk
    rw [h, hnorm l hl, zpow_right_inj₀ (by positivity) hp1.ne'] at this
    exact Nat.modEq_iff_dvd.2 ⟨(P.coeff k).valuation - (P.coeff l).valuation, by linarith⟩

theorem natDegree_minpoly_sub_one (ζ : PadicAlgCl p) :
    (minpoly ℚ_[p] (ζ - 1)).natDegree = (minpoly ℚ_[p] ζ).natDegree := by
  rw [← map_one (algebraMap ℚ_[p] (PadicAlgCl p)), minpoly.sub_algebraMap, natDegree_comp,
    natDegree_X_add_C, mul_one]

theorem minpoly_eq_cyclotomic (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    minpoly ℚ_[p] ζ = Polynomial.cyclotomic (p ^ (n + 1)) ℚ_[p] := by
  have hm (x : PadicAlgCl p) := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x)
  refine (eq_of_monic_of_dvd_of_natDegree_le (hm ζ) (cyclotomic.monic _ _) (minpoly.dvd _ _ ?_) ?_).symm
  · rw [← eval_map_algebraMap, map_cyclotomic]
    exact hζ.isRoot_cyclotomic (NeZero.pos _)
  · rw [natDegree_cyclotomic, ← natDegree_minpoly_sub_one]
    exact not_lt.1 fun h => (hm (ζ - 1)).ne_zero <| Polynomial.ext fun i => by
      simpa using norm_coeff_le hζ h i

theorem exists_apply_eq (hζ : IsPrimitiveRoot ζ (p ^ (n + 1)))
    (hξ : IsPrimitiveRoot ξ (p ^ (n + 1))) : ∃ g : LocalGroup p, g ζ = ξ :=
  (Normal.minpoly_eq_iff_mem_orbit (PadicAlgCl p)).1
    ((minpoly_eq_cyclotomic hξ).trans (minpoly_eq_cyclotomic hζ).symm)

theorem apply_eq_pow_iff (hζ : IsPrimitiveRoot ζ (p ^ n)) (g : LocalGroup p) (k : ℕ) :
    g ζ = ζ ^ k ↔ ‖cyclotomic g - k‖ ≤ (p : ℝ)⁻¹ ^ n := by
  rw [show g ζ = _ from cyclotomicCharacter.spec p g.toRingEquiv ζ hζ.1,
    (hζ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf,
    ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ← map_natCast (PadicInt.toZModPow n) k,
    ← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow,
    zpow_neg, zpow_natCast, inv_pow]
  rfl

theorem apply_eq_self_iff (hζ : IsPrimitiveRoot ζ (p ^ n)) (g : LocalGroup p) :
    g ζ = ζ ↔ ‖cyclotomic g - 1‖ ≤ (p : ℝ)⁻¹ ^ n := by
  simpa using apply_eq_pow_iff hζ g 1

theorem exists_lt_norm_cyclotomic_sub {S : Set (LocalGroup p)} (hS : IsClosed S) {a : ℚ_[p]}
    (ha : ∀ g ∈ S, cyclotomic g ≠ a) :
    ∃ n : ℕ, ∀ g ∈ S, (p : ℝ)⁻¹ ^ (n + 1) < ‖cyclotomic g - a‖ := by
  obtain ⟨ε, hε, h⟩ := hS.isCompact.exists_forall_le' (f := fun g => ‖cyclotomic g - a‖)
    (continuous_cyclotomic.sub continuous_const).norm.continuousOn
    fun g hg => norm_sub_pos_iff.2 (ha g hg)
  have hp1 := inv_lt_one_of_one_lt₀ (one_lt_prime p)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hp1
  exact ⟨n, fun g hg => (pow_le_pow_of_le_one (by positivity) hp1.le n.le_succ).trans_lt
    (hn.trans_le (h g hg))⟩

theorem exists_cyclotomic_eq {k : ℕ} (hk : k.Coprime p) : ∃ g : LocalGroup p, cyclotomic g = k := by
  by_contra! h
  obtain ⟨n, hn⟩ := exists_lt_norm_cyclotomic_sub isClosed_univ fun g _ => h g
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ (n + 1))
  obtain ⟨g, hg⟩ := exists_apply_eq hζ (hζ.pow_of_coprime k (hk.pow_right _))
  exact (hn g trivial).not_ge ((apply_eq_pow_iff hζ g k).1 hg)

variable (p) in
def cyclotomicHom : LocalGroup p →* ℚ_[p] := ⟨⟨cyclotomic, cyclotomic_one⟩, cyclotomic_mul⟩

variable (p) in
abbrev towerGroup : Subgroup (LocalGroup p) := (cyclotomicHom p).ker

theorem exists_cyclotomic_zpow_ne_one (G : OpenSubgroup (LocalGroup p)) :
    ∃ γ ∈ G, ∀ j : ℤ, j ≠ 0 → cyclotomic γ ^ j ≠ 1 := by
  obtain ⟨g, hg⟩ := exists_cyclotomic_eq (p := p) (k := p + 1) (by simp)
  obtain ⟨m, hm, -, hG⟩ := G.1.exists_pow_mem_of_index_ne_zero G.1.index_ne_zero_of_finite g
  refine ⟨g ^ m, hG, fun j hj h => hj ?_⟩
  rw [show cyclotomic (g ^ m) = cyclotomic g ^ m from map_pow (cyclotomicHom p) g m, hg] at h
  have h1 : 1 < ((p : ℚ) + 1) ^ m := one_lt_pow₀ (by simpa using hp.out.pos) hm.ne'
  exact (zpow_eq_one_iff_right₀ (by positivity) h1.ne').1
    (Rat.cast_injective (α := ℚ_[p]) (by simpa using h))

variable (p) in
abbrev meanTrace : PadicAlgCl p →ₗ[ℚ_[p]] ℚ_[p] := Algebra.normalizedTrace _ _

theorem meanTrace_one : meanTrace p 1 = 1 := by
  rw [← map_one (algebraMap ℚ_[p] (PadicAlgCl p)), Algebra.normalizedTrace_algebraMap_apply_eq_self]

theorem meanTrace_conj (g : LocalGroup p) (x : PadicAlgCl p) : meanTrace p (g x) = meanTrace p x :=
  Algebra.normalizedTrace_map _ _ g.toAlgHom x

theorem norm_meanTrace_rootOfUnity (hζ : ζ ^ p ^ n = 1) : ‖meanTrace p ζ‖ ≤ 1 := by
  by_cases h : ζ = 1
  · rw [h, meanTrace_one, norm_one]
  obtain ⟨m, hm⟩ := exists_isPrimitiveRoot hζ h
  have hpos := Nat.totient_pos.2 (NeZero.pos (p ^ (m + 1)))
  rw [Algebra.normalizedTrace_minpoly, minpoly_eq_cyclotomic hm,
    nextCoeff_of_natDegree_pos (by rwa [natDegree_cyclotomic]), natDegree_cyclotomic]
  cases m with
  | zero =>
    rw [zero_add, pow_one, Nat.totient_prime hp.out, norm_smul, norm_inv,
      Padic.norm_natCast_p_sub_one, ← map_cyclotomic_int, coeff_map]
    simpa using Padic.norm_int_le_one _
  | succ m =>
    have hd : p ∣ (p ^ (m + 1 + 1)).totient := by
      rw [Nat.totient_prime_pow_succ hp.out]
      exact (dvd_pow_self p m.succ_ne_zero).mul_right _
    generalize (p ^ (m + 1 + 1)).totient = d at hd hpos
    rw [pow_succ, ← cyclotomic_expand_eq_cyclotomic hp.out (dvd_pow_self p m.succ_ne_zero),
      coeff_expand hp.out.pos, if_neg fun h => hp.out.not_dvd_one ((Nat.dvd_sub_iff_right hpos hd).1 h)]
    simp

theorem norm_meanTrace_le_of_tower {x : PadicAlgCl p} (hx : ∀ g ∈ towerGroup p, g x = x) :
    ‖meanTrace p x‖ ≤ p * ‖x‖ := by
  obtain ⟨n, hn⟩ := exists_lt_norm_cyclotomic_sub (a := 1)
    (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) x).isClosed_compl fun g hg h => hg (hx g h)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ (n + 1))
  have hmem : x ∈ ℚ_[p]⟮ζ - 1⟯ := by
    refine (InfiniteGalois.fixedField_fixingSubgroup _).le fun g => by_contra fun h => ?_
    refine (hn g h).not_ge ((apply_eq_self_iff hζ g).1 ?_)
    simpa using g.2 ⟨_, mem_adjoin_simple_self _ _⟩
  obtain ⟨P, hP, hxP⟩ := (adjoin.powerBasis
    (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) (ζ - 1))).exists_eq_aeval ⟨x, hmem⟩
  rw [adjoin.powerBasis_dim, natDegree_minpoly_sub_one, minpoly_eq_cyclotomic hζ,
    natDegree_cyclotomic] at hP
  obtain rfl : x = aeval (ζ - 1) P :=
    (congrArg Subtype.val hxP).trans (AdjoinSimple.coe_aeval_gen_apply _ _ _)
  have key (i k : ℕ) : ‖meanTrace p (ζ ^ k * (ζ - 1) ^ i)‖ ≤ 1 := by
    induction i generalizing k with
    | zero => exact norm_meanTrace_rootOfUnity (n := n + 1) (by simp [pow_right_comm _ k, hζ.1])
    | succ i ih =>
      refine le_of_eq_of_le ?_ (norm_sub_le_of_le (ih (k + 1)) (ih k))
      rw [← map_sub]
      congr 2
      ring
  conv_lhs => rw [aeval_eq_sum_range, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  rw [map_smul, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (by simpa using key i 0)).trans (norm_coeff_le hζ hP i)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Tate
