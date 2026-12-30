import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Part08
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
section
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]
theorem wittVector_congr_map (φ : R →+* S) {j : ℕ} {x y : WittVector p R} (h : Ej j x y) :
    Ej j (WittVector.map φ x) (WittVector.map φ y) := fun i hi => by
  simp only [WittVector.map_coeff, h i hi]
theorem wittVector_congr_of_map_injective (φ : R →+* S) (hφ : Function.Injective φ) {j : ℕ} {x y : WittVector p R}
    (h : Ej j (WittVector.map φ x) (WittVector.map φ y)) : Ej j x y := fun i hi => by
  have := h i hi
  simp only [WittVector.map_coeff] at this
  exact hφ this
theorem wittVector_map_frobenius [CharP R p] [CharP S p] (φ : R →+* S) (x : WittVector p R) :
    WittVector.map φ (WittVector.frobenius x) = WittVector.frobenius (WittVector.map φ x) := by
  ext i; simp [WittVector.map_coeff, WittVector.coeff_frobenius_charP]
theorem wittVector_frobenius_iterate_eq_map [CharP R p] (k : ℕ) (x : WittVector p R) :
    WittVector.frobenius^[k] x = WittVector.map (iterateFrobenius R p k) x := by
  induction k with
  | zero => ext i; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i; simp [WittVector.map_coeff, WittVector.coeff_frobenius_charP, iterateFrobenius_def, pow_succ, pow_mul]
theorem wittVector_frobenius_iterate_sub_eq_sum (y : WittVector p R) [CharP R p] (n : ℕ) :
    WittVector.frobenius^[n] y - y = ∑ k ∈ Finset.range n, WittVector.frobenius^[k] (WittVector.frobenius y - y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, Function.iterate_succ_apply]
    simp only [wittVector_frobenius_iterate_eq_map, map_sub]; ring
variable [CharP R p] [PerfectRing R p]
theorem wittVector_congr_iff_pow_dvd_sub {j : ℕ} {x y : WittVector p R} : Ej j x y ↔ (p : WittVector p R) ^ j ∣ x - y := by
  rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_pow_iff_le_coeff_eq_zero,
    ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero]; rfl
theorem witt_dvd_iff_constantCoeff_eq_zero {x : WittVector p R} : (p : WittVector p R) ∣ x ↔ WittVector.constantCoeff x = 0 := by
  rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_iff_coeff_zero_eq_zero]; rfl
omit [PerfectRing R p] in
theorem wittVector_constantCoeff_frobenius (x : WittVector p R) :
    WittVector.constantCoeff (WittVector.frobenius x) = WittVector.constantCoeff x ^ p :=
  WittVector.coeff_frobenius_charP p x 0
theorem exists_pow_dvd_frobenius_sub_self_sub (h : ∀ c : R, ∃ z, z ^ p - z = c) (b : WittVector p R) (j : ℕ) :
    ∃ y, (p : WittVector p R) ^ j ∣ WittVector.frobenius y - y - b := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨y, e, he⟩ := ih
    obtain ⟨z, hz⟩ := h (-WittVector.constantCoeff e)
    refine ⟨y + (p : WittVector p R) ^ j * WittVector.teichmuller p z, ?_⟩
    have : WittVector.frobenius (y + (p : WittVector p R) ^ j * WittVector.teichmuller p z) - (y + (p : WittVector p R) ^ j * WittVector.teichmuller p z) - b
        = (p : WittVector p R) ^ j * (e + (WittVector.frobenius (WittVector.teichmuller p z) - WittVector.teichmuller p z)) := by
      simp only [map_add, map_mul, map_pow, map_natCast]; linear_combination he
    rw [this, pow_succ]
    refine mul_dvd_mul_left _ (witt_dvd_iff_constantCoeff_eq_zero.2 ?_)
    have h0 : WittVector.constantCoeff (WittVector.teichmuller p z) = z := rfl
    rw [map_add, map_sub, wittVector_constantCoeff_frobenius, h0, hz]; ring
end
section
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
omit [PerfectRing k p] in
theorem exists_eq_natCast_of_pow_char_eq (c : k) (h : c ^ p = c) : ∃ m : ℕ, c = m := by
  have : c ∈ (⊥ : Subfield k) := (Subfield.mem_bot_iff_pow_eq_self k p).2 h
  rw [mem_bot_iff_intCast p k] at this
  obtain ⟨z, rfl⟩ := this
  refine ⟨(z % p).toNat, ?_⟩
  have h0 : (0 : ℤ) ≤ z % p := Int.emod_nonneg _ (by exact_mod_cast hp.out.ne_zero)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h0, CharP.intCast_eq_intCast k p]
  exact (Int.mod_modEq _ _).symm
theorem exists_pow_dvd_sub_natCast_of_frobenius (y : WittVector p k) (j : ℕ) (h : (p : WittVector p k) ^ j ∣ WittVector.frobenius y - y) :
    ∃ n : ℕ, (p : WittVector p k) ^ j ∣ y - n := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨n, u, hu⟩ := ih ((pow_dvd_pow _ (Nat.le_succ j)).trans h)
    have hy : y = n + p ^ j * u := by linear_combination hu
    have h1 : WittVector.frobenius y - y = p ^ j * (WittVector.frobenius u - u) := by
      rw [hy]; simp only [map_add, map_mul, map_pow, map_natCast]; ring
    rw [h1, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (WittVector.p_nonzero p k)), witt_dvd_iff_constantCoeff_eq_zero,
      map_sub, wittVector_constantCoeff_frobenius, sub_eq_zero] at h
    obtain ⟨m, hm⟩ := exists_eq_natCast_of_pow_char_eq _ h
    refine ⟨n + p ^ j * m, ?_⟩
    have : y - ((n + p ^ j * m : ℕ) : WittVector p k) = p ^ j * (u - m) := by rw [hy]; push_cast; ring
    rw [this, pow_succ]
    exact mul_dvd_mul_left _ (witt_dvd_iff_constantCoeff_eq_zero.2 (by rw [map_sub, hm, map_natCast, sub_self]))
theorem int_pow_dvd_of_wittVector_pow_dvd (j : ℕ) : ∀ z : ℤ, (p : WittVector p k) ^ j ∣ (z : WittVector p k) → (p : ℤ) ^ j ∣ z := by
  induction j with
  | zero => simp
  | succ j ih =>
    intro z h
    have h1 := witt_dvd_iff_constantCoeff_eq_zero.1 ((dvd_pow_self _ (Nat.succ_ne_zero j)).trans h)
    rw [map_intCast, CharP.intCast_eq_zero_iff k p] at h1
    obtain ⟨u, rfl⟩ := h1
    rw [pow_succ'] at h ⊢
    push_cast at h
    rw [mul_dvd_mul_iff_left (WittVector.p_nonzero p k)] at h
    exact mul_dvd_mul_left _ (ih u h)
theorem zpow_eq_one_of_wittVector_pow_dvd {G : Type} [Group G] {ζ : G} {j : ℕ} (hζ : ζ ^ p ^ j = 1) (z : ℤ)
    (h : (p : WittVector p k) ^ j ∣ (z : WittVector p k)) : ζ ^ z = 1 := by
  obtain ⟨u, rfl⟩ := int_pow_dvd_of_wittVector_pow_dvd j z h
  rw [zpow_mul, ← Nat.cast_pow, zpow_natCast, hζ, one_zpow]
theorem pow_eq_pow_of_wittVector_pow_dvd_sub {G : Type} [Group G] {ζ : G} {j : ℕ} (hζ : ζ ^ p ^ j = 1) (n m : ℕ)
    (h : (p : WittVector p k) ^ j ∣ (n : WittVector p k) - m) : ζ ^ n = ζ ^ m := by
  have := zpow_eq_one_of_wittVector_pow_dvd (k := k) hζ ((n : ℤ) - m) (by push_cast; exact h)
  rwa [zpow_sub, mul_inv_eq_one, zpow_natCast, zpow_natCast] at this
end
theorem exists_artinSchreier_root₃ {p : ℕ} (hp : p.Prime) {k : Type} [Field k] [IsAlgClosed k] (c : k) : ∃ z : k, z ^ p - z = c := by
  have h1 : (X + C c : k[X]).degree < (X ^ p : k[X]).degree := by
    rw [degree_X_add_C, degree_X_pow]; exact_mod_cast hp.one_lt
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ p - (X + C c) : k[X]) (by
    rw [degree_sub_eq_left_of_degree_lt h1, degree_X_pow]; exact_mod_cast hp.ne_zero)
  refine ⟨z, ?_⟩
  simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_add, eval_C] at hz
  linear_combination hz
theorem charP_and_charP_closure {l p : ℕ} {ka K : Type} [Field ka] [Field K] [Algebra ka K] (h : IsFunctionFieldCharPrimeToEll l p ka K) :
    CharP K p ∧ CharP (Cl K) p := by
  have := h.2.2.2.1
  have h1 : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  exact ⟨h1, inferInstance⟩

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
