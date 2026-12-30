import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField CharactersWithLocalConditions Polynomial
noncomputable section
namespace ArtinGaloisProofs.GrunwaldWangTheorem

theorem one_sub_dvd {R : Type*} [CommRing R] [IsDomain R] {p : ℕ} (hp : 1 < p) {ω : R} (hω : IsPrimitiveRoot ω p) :
    (1 - ω) ∣ (p : R) := by
  have e : (p : R) = ∑ i ∈ Finset.range p, (1 - ω ^ i) := by
    rw [Finset.sum_sub_distrib, hω.geom_sum_eq_zero hp, sub_zero]; simp
  rw [e]
  exact Finset.dvd_sum fun i _ => by simpa using sub_dvd_pow_sub_pow (1 : R) ω i

theorem finrank_lt {p : ℕ} (hp : p.Prime) (k : Fld) {ζ : Qb} (hζ : IsPrimitiveRoot ζ p) :
    Module.finrank k (IntermediateField.adjoin k {ζ}) < p := by
  have hi : IsIntegral k ζ := IsIntegral.of_pow hp.pos (by rw [hζ.pow_eq_one]; exact isIntegral_one)
  rw [IntermediateField.adjoin.finrank hi]
  have hr : aeval ζ (cyclotomic p k) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact (hζ.isRoot_cyclotomic hp.pos)
  have := natDegree_le_of_dvd (minpoly.dvd k ζ hr) (cyclotomic_ne_zero p k)
  rw [natDegree_cyclotomic, Nat.totient_prime hp] at this
  exact lt_of_le_of_lt this (Nat.sub_lt hp.pos one_pos)

theorem not_pow_adj {p : ℕ} (hp : p.Prime) (k : Fld) {ζ : Qb} (hζ : IsPrimitiveRoot ζ p) (a : k) (ha : a ≠ 0)
    (hna : ∀ y : k, y ^ p ≠ a) (y : Qb) (hy : y ∈ IntermediateField.adjoin k {ζ}) : y ^ p ≠ (a : Qb) := by
  intro hyp
  have hi : IsIntegral k ζ := IsIntegral.of_pow hp.pos (by rw [hζ.pow_eq_one]; exact isIntegral_one)
  haveI : FiniteDimensional k (IntermediateField.adjoin k {ζ}) := IntermediateField.adjoin.finiteDimensional hi
  let y' : IntermediateField.adjoin k {ζ} := ⟨y, hy⟩
  have hy' : y' ^ p = algebraMap k (IntermediateField.adjoin k {ζ}) a := Subtype.ext (by simpa using hyp)
  have hd0 : 0 < Module.finrank k (IntermediateField.adjoin k {ζ}) := Module.finrank_pos
  have hdp := finrank_lt hp k hζ
  set d := Module.finrank k (IntermediateField.adjoin k {ζ})
  have hn : (Algebra.norm k y') ^ p = a ^ d := by rw [← map_pow, hy', Algebra.norm_algebraMap]
  have hc : Nat.Coprime d p := Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt hd0 hdp))
  have hb : ((Nat.gcd d p : ℕ) : ℤ) = d * Nat.gcdA d p + p * Nat.gcdB d p := Nat.gcd_eq_gcd_ab d p
  rw [Nat.Coprime.gcd_eq_one hc, Nat.cast_one] at hb
  have hN0 : Algebra.norm k y' ≠ 0 := fun e => by
    rw [e, zero_pow hp.ne_zero] at hn; exact ha (pow_eq_zero_iff (Nat.pos_iff_ne_zero.1 hd0) |>.1 hn.symm)
  let A : kˣ := Units.mk0 a ha
  let N : kˣ := Units.mk0 _ hN0
  have hNu : N ^ p = A ^ d := Units.ext (by simp [N, A, hn])
  let z : kˣ := N ^ Nat.gcdA d p * A ^ Nat.gcdB d p
  have hz : z ^ p = A := by
    rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm (Nat.gcdA d p), zpow_mul, zpow_natCast, hNu,
      ← zpow_natCast, ← zpow_mul, ← zpow_add, mul_comm (Nat.gcdB d p), ← hb, zpow_one]
  exact hna z (by simpa [A] using congrArg Units.val hz)

theorem le_res (k : Fld) (S : Set Qb) : k ≤ (IntermediateField.adjoin k S).restrictScalars ℚ := fun x hx =>
  (IntermediateField.mem_restrictScalars (K := ℚ)).2 (IntermediateField.algebraMap_mem (IntermediateField.adjoin k S) (⟨x, hx⟩ : k))

def KummerAdjoinField (k : Fld) (α ζ : Qb) : Fld := k ⊔ IntermediateField.adjoin ℚ {α, ζ}

theorem mem_gal_kummerField_of_fixes (k : Fld) (α ζ : Qb) (σ : G) (hk : σ ∈ Gal k) (hα : σ α = α) (hζ : σ ζ = ζ) :
    σ ∈ Gal (KummerAdjoinField k α ζ) := by
  show σ ∈ (KummerAdjoinField k α ζ).fixingSubgroup
  rw [KummerAdjoinField, IntermediateField.fixingSubgroup_sup]
  refine ⟨hk, (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_⟩
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact hα
    · rw [Set.mem_singleton_iff.1 hx]; exact hζ
  | algebraMap x => exact σ.commutes x
  | add x y _ _ h1 h2 => rw [map_add, h1, h2]
  | inv x _ h => rw [map_inv₀, h]
  | mul x y _ _ h1 h2 => rw [map_mul, h1, h2]

theorem le_and_mem_kummerField (k : Fld) (α ζ : Qb) : k ≤ KummerAdjoinField k α ζ ∧ α ∈ KummerAdjoinField k α ζ ∧ ζ ∈ KummerAdjoinField k α ζ :=
  ⟨le_sup_left, le_sup_right (a := k) (IntermediateField.subset_adjoin _ _ (by simp)),
    le_sup_right (a := k) (IntermediateField.subset_adjoin _ _ (by simp))⟩

theorem exists_sigma {p : ℕ} (hp : p.Prime) (k : Fld) {ζ α : Qb} (hζ : IsPrimitiveRoot ζ p) (a : k) (ha : a ≠ 0)
    (hna : ∀ y : k, y ^ p ≠ a) (hα : α ^ p = (a : Qb)) : ∃ σ ∈ Gal k, σ ζ = ζ ∧ σ α ≠ α := by
  have hkK := le_res k {ζ}
  have hζK : ζ ∈ (IntermediateField.adjoin k {ζ}).restrictScalars ℚ :=
    (IntermediateField.mem_restrictScalars (K := ℚ)).2 (IntermediateField.mem_adjoin_simple_self k ζ)
  by_contra hc
  push Not at hc
  refine not_pow_adj hp k hζ a ha hna α ((IntermediateField.mem_restrictScalars (K := ℚ)).1 ?_) hα
  exact mem_of_fixed fun g hg => hc g (Gal_anti hkK hg) (mem_Gal.1 hg ζ hζK)

theorem galOver {p : ℕ} (hp : p.Prime) (k : Fld) [FiniteDimensional ℚ k] {ζ α : Qb} (hζ : IsPrimitiveRoot ζ p)
    (a : k) (ha : a ≠ 0) (hα : α ^ p = (a : Qb)) :
    FiniteDimensional ℚ (KummerAdjoinField k α ζ) ∧ GalOver k (KummerAdjoinField k α ζ) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have fd : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {α, ζ}) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨hkN, αN, ζN⟩ := le_and_mem_kummerField k α ζ
  have α0 : α ≠ 0 := fun e => ha (by
    rw [e, zero_pow hp.ne_zero] at hα; exact Subtype.ext hα.symm)
  refine ⟨IntermediateField.finiteDimensional_sup _ _, hkN, fun g hg h hh => ?_⟩
  have hgi : g⁻¹ ∈ Gal k := inv_mem hg
  refine mem_gal_kummerField_of_fixes k α ζ _ (mem_Gal.2 fun x hx => ?_) ?_ ?_
  · simp only [AlgEquiv.mul_apply]
    rw [mem_Gal.1 hgi x hx, mem_Gal.1 hh x (hkN hx), mem_Gal.1 hg x hx]
  · have e1 : (g⁻¹ α / α) ^ p = 1 := by
      rw [div_pow, ← map_pow, hα, mem_Gal.1 hgi _ a.2, ← hα, div_self (pow_ne_zero _ α0)]
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one e1
    have e2 : g⁻¹ α = ζ ^ i * α := by rw [hi, div_mul_cancel₀ _ α0]
    simp only [AlgEquiv.mul_apply]
    rw [e2, mem_Gal.1 hh _ (mul_mem (pow_mem ζN i) αN), ← e2]
    exact AlgEquiv.apply_symm_apply g α
  · have e1 : (g⁻¹ ζ) ^ p = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one e1
    simp only [AlgEquiv.mul_apply]
    rw [← hi, mem_Gal.1 hh _ (pow_mem ζN i), hi]
    exact AlgEquiv.apply_symm_apply g ζ

end ArtinGaloisProofs.GrunwaldWangTheorem
