import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupOpenSubgroups.InertiaAndWildInertia
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OpenSubgroupsBoundedIndex
open LocalCorrespondence

variable {x : LF}

theorem prime_p (x : LF) : ∃ p : ℕ, p.Prime ∧ ‖(p : x.K)‖ < 1 ∧ ∀ n : ℕ, ¬ p ∣ n → ‖(n : x.K)‖ = 1 := by
  have := ArtinGaloisProofs.NormCharacterOnUnits.res_finite x
  set k := IsLocalRing.ResidueField (x.v.adicCompletionIntegers x.F)
  set p := ringChar k with hp
  have hc : CharP k p := ringChar.charP k
  have hp0 : p ≠ 0 := CharP.char_ne_zero_of_finite k p
  have hpp : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right hp0
  have hres : ∀ n : ℕ, ‖(n : x.K)‖ ≤ 1 ∧ ArtinGaloisProofs.NormCharacterOnUnits.res (n : x.K) = (n : k) := by
    intro n
    induction n with
    | zero => simp only [Nat.cast_zero, norm_zero, zero_le_one, true_and]
              exact (ArtinGaloisProofs.NormCharacterOnUnits.res_eq_zero (by simp)).2 (by simp)
    | succ n ih =>
      refine ⟨MaassForm.norm_nat_le x.v (n + 1), ?_⟩
      rw [Nat.cast_succ, ArtinGaloisProofs.NormCharacterOnUnits.res_add ih.1 (by simp), ih.2, ArtinGaloisProofs.NormCharacterOnUnits.res_one, Nat.cast_succ]
  refine ⟨p, hpp, ?_, fun n hn => ?_⟩
  · have := (hres p).2
    rw [CharP.cast_eq_zero k p] at this
    exact (ArtinGaloisProofs.NormCharacterOnUnits.res_eq_zero (hres p).1).1 this
  · have h1 := hres n
    have h2 : (n : k) ≠ 0 := fun h => hn ((CharP.cast_eq_zero_iff k p n).1 h)
    refine le_antisymm h1.1 (not_lt.1 fun h3 => h2 ?_)
    rw [← h1.2]
    exact (ArtinGaloisProofs.NormCharacterOnUnits.res_eq_zero h1.1).2 h3

theorem q_gt (x : LF) : (1 : ℝ) < x.q := by
  have := ArtinGaloisProofs.WeilGroupInducedCharacters.q_two x
  exact_mod_cast (by omega : 1 < x.q)

theorem disc (L : IntermediateField x.K x.Kb) [FiniteDimensional x.K L] {z : x.Kb} (hz : z ∈ L) (h0 : z ≠ 0) :
    ∃ k : ℤ, nK x z ^ (Module.finrank x.K L).factorial = (x.q : ℝ) ^ k := by
  set d := (minpoly x.K z).natDegree with hd
  have hd0 : 0 < d := LocalCorrespondence.ExtensionUniformizerNorm.deg_pos z
  have hdn : d ≤ Module.finrank x.K L := by
    have := minpoly.natDegree_le (A := x.K) (⟨z, hz⟩ : L)
    rwa [IntermediateField.minpoly_eq] at this
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hd0 hdn
  have hc0 : (minpoly x.K z).coeff 0 ≠ 0 := by
    intro h
    have := minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral (R := x.K) z) h0
    exact this h
  obtain ⟨j, hj⟩ := SymplecticTransfer.exists_norm_zpow hc0
  have e1 : nK x z ^ d = ‖(minpoly x.K z).coeff 0‖ := by
    rw [nK, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow x.K x.Kb z, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _), ← hd]
    rw [one_div, inv_mul_cancel₀ (by exact_mod_cast hd0.ne'), Real.rpow_one]
  refine ⟨j * c, ?_⟩
  rw [hc, pow_mul, e1, hj, ← zpow_natCast, ← zpow_mul]
  rfl


theorem contract (L : IntermediateField x.K x.Kb) [FiniteDimensional x.K L] {a b : x.Kb} (ha : a ∈ L) (hb : b ∈ L)
    (ha0 : a ≠ 0) (hab : nK x a < nK x b) :
    nK x a ^ (Module.finrank x.K L).factorial * x.q ≤ nK x b ^ (Module.finrank x.K L).factorial := by
  have hb0 : b ≠ 0 := by
    rintro rfl; rw [closure_norm_zero] at hab; exact absurd hab (not_lt.2 (closure_norm_nonneg a))
  obtain ⟨ka, hka⟩ := disc L ha ha0
  obtain ⟨kb, hkb⟩ := disc L hb hb0
  have hD : (Module.finrank x.K L).factorial ≠ 0 := Nat.factorial_ne_zero _
  have h1 : nK x a ^ (Module.finrank x.K L).factorial < nK x b ^ (Module.finrank x.K L).factorial :=
    pow_lt_pow_left₀ hab (closure_norm_nonneg a) hD
  rw [hka, hkb] at h1 ⊢
  have hq := q_gt x
  have h2 : ka < kb := (zpow_lt_zpow_iff_right₀ hq).1 h1
  calc (x.q : ℝ) ^ ka * x.q = (x.q : ℝ) ^ (ka + 1) := by rw [zpow_add_one₀ (by linarith)]
    _ ≤ (x.q : ℝ) ^ kb := zpow_le_zpow_right₀ hq.le (by omega)

theorem closureSpectralNorm_sum_pow_le {ι : Type*} (s : Finset ι) (f : ι → x.Kb) {D : ℕ} (hD : 0 < D) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, nK x (f i) ^ D ≤ C) : nK x (∑ i ∈ s, f i) ^ D ≤ C := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, closure_norm_zero, zero_pow hD.ne']; exact hC
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have h1 := h i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    calc nK x (f i + ∑ j ∈ s, f j) ^ D ≤ (max (nK x (f i)) (nK x (∑ j ∈ s, f j))) ^ D :=
          pow_le_pow_left₀ (closure_norm_nonneg _) (closure_norm_add_le_max _ _) D
      _ ≤ C := by
          rcases le_total (nK x (f i)) (nK x (∑ j ∈ s, f j)) with hh | hh
          · rw [max_eq_right hh]; exact h2
          · rw [max_eq_left hh]; exact h1

theorem closure_norm_natCast_smul_le (n : ℕ) (u : x.Kb) : nK x ((n : x.K) • u) ≤ nK x u := by
  rw [Algebra.smul_def, closureSpectralNorm_mul, closure_norm_algebraMap]
  exact mul_le_of_le_one_left (closure_norm_nonneg _) (MaassForm.norm_nat_le x.v n)


theorem res_mem (M : IntermediateField x.K x.Kb) [Normal x.K M] (w : x.W) {u : x.Kb} (hu : u ∈ M) :
    w.1.1 u ∈ M := by
  have := res_apply M w ⟨u, hu⟩
  rw [← this]
  exact (res M w ⟨u, hu⟩).2

theorem wild_pow {p : ℕ} (hp : p.Prime) (hpn : ∀ n : ℕ, ¬ p ∣ n → ‖(n : x.K)‖ = 1) {σ : x.W}
    (hσ : σ ∈ Wild x) (M : IntermediateField x.K x.Kb) [FiniteDimensional x.K M] [IsGalois x.K M] :
    ∃ a : ℕ, σ ^ (p ^ a) ∈ WeilFixingSubgroup M := by
  set g := res M σ with hg
  have ho : orderOf g ≠ 0 := (orderOf_pos g).ne'
  obtain ⟨a, m, hm, hom⟩ := Nat.exists_eq_pow_mul_and_not_dvd ho p hp.ne_one
  have hm0 : m ≠ 0 := by rintro rfl; exact ho (by rw [hom, mul_zero])
  refine ⟨a, ?_⟩
  set τ := σ ^ (p ^ a) with hτdef
  have hτ : τ ∈ Wild x := pow_mem hσ _
  have hτm : τ ^ m ∈ WeilFixingSubgroup M := by
    rw [← ker_res, MonoidHom.mem_ker, map_pow, hτdef, map_pow, ← pow_mul, ← hom]
    exact pow_orderOf_eq_one g
  rw [mem_weilFixingSubgroup_iff]
  intro z hz
  by_contra hne
  set T : x.Kb →ₗ[x.K] x.Kb := τ.1.1.toLinearMap with hT
  set E : Module.End x.K x.Kb := T - 1 with hE
  have hEu : ∀ u, E u = τ.1.1 u - u := fun u => rfl
  have hEM : ∀ u ∈ M, E u ∈ M := fun u hu => by
    rw [hEu]; exact M.sub_mem (res_mem M τ hu) hu
  have hEj : ∀ j, (E ^ j) z ∈ M := by
    intro j
    induction j with
    | zero => simpa using hz
    | succ j ih => rw [pow_succ', Module.End.mul_apply]; exact hEM _ ih
  have hTn : ∀ n u, (τ ^ n).1.1 u = (T ^ n) u := by
    intro n
    induction n with
    | zero => intro u; rfl
    | succ n ih => intro u; rw [pow_succ, mul_fst, ih, pow_succ, Module.End.mul_apply]; rfl
  have hbin : ∑ j ∈ Finset.range (m + 1), ((m.choose j : ℕ) : x.K) • (E ^ j) z = z := by
    have h1 : (T ^ m) z = z := by rw [← hTn]; exact mem_weilFixingSubgroup_iff.1 hτm z hz
    have h2 : T = E + 1 := by rw [hE, sub_add_cancel]
    rw [h2, (Commute.one_right E).add_pow, LinearMap.sum_apply] at h1
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
    rw [one_pow, mul_one, Module.End.mul_apply, Module.End.natCast_apply, map_nsmul, Nat.cast_smul_eq_nsmul]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hbin
  simp only [Nat.choose_zero_right, Nat.choose_one_right, pow_zero, Module.End.one_apply, Nat.cast_one,
    one_smul, pow_one, zero_add] at hbin
  set B := nK x (E z) with hB
  have hEz : E z ≠ 0 := by rw [hEu]; exact sub_ne_zero.2 hne
  have hB0 : 0 < B := closure_norm_pos hEz
  set D := (Module.finrank x.K M).factorial with hD
  have hD0 : 0 < D := Nat.factorial_pos _
  have hdec : ∀ j, nK x ((E ^ (j + 2)) z) ≤ nK x ((E ^ (j + 1)) z) ∧
      ((E ^ (j + 2)) z ≠ 0 → nK x ((E ^ (j + 2)) z) ^ D * x.q ≤ nK x ((E ^ (j + 1)) z) ^ D) := by
    intro j
    have e1 : (E ^ (j + 2)) z = E ((E ^ (j + 1)) z) := by rw [pow_succ' E (j + 1), Module.End.mul_apply]
    by_cases h0 : (E ^ (j + 1)) z = 0
    · have : (E ^ (j + 2)) z = 0 := by rw [e1, h0, map_zero]
      exact ⟨by rw [this, closure_norm_zero]; exact closure_norm_nonneg _, fun h => absurd this h⟩
    · have hlt : nK x ((E ^ (j + 2)) z) < nK x ((E ^ (j + 1)) z) := by
        rw [e1, hEu]; exact hτ _ h0
      exact ⟨hlt.le, fun h => contract M (hEj _) (hEj _) h hlt⟩
  have hle : ∀ j, nK x ((E ^ (j + 1)) z) ≤ B := by
    intro j
    induction j with
    | zero => simp [hB]
    | succ j ih => exact (hdec j).1.trans ih
  have hsmall : ∀ j, nK x ((E ^ (j + 2)) z) ^ D * x.q ≤ B ^ D := by
    intro j
    by_cases h0 : (E ^ (j + 2)) z = 0
    · rw [h0, closure_norm_zero, zero_pow hD0.ne', zero_mul]; exact pow_nonneg hB0.le _
    · exact ((hdec j).2 h0).trans (pow_le_pow_left₀ (closure_norm_nonneg _) (hle j) D)
  have hq := q_gt x
  have hsum : nK x (∑ j ∈ Finset.range m', ((m' + 1).choose (j + 1 + 1) : x.K) • (E ^ (j + 1 + 1)) z) ^ D
      ≤ B ^ D / x.q := by
    refine closureSpectralNorm_sum_pow_le _ _ hD0 (div_nonneg (pow_nonneg hB0.le _) (by linarith)) fun j _ => ?_
    rw [le_div_iff₀ (by linarith)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (closure_norm_nonneg _) (closure_norm_natCast_smul_le _ _) D) (by linarith)).trans
      (hsmall j)
  have hmE : ((m' + 1 : ℕ) : x.K) • E z = -(∑ j ∈ Finset.range m', ((m' + 1).choose (j + 1 + 1) : x.K) •
      (E ^ (j + 1 + 1)) z) := by
    rw [eq_neg_iff_add_eq_zero]
    have := hbin
    push_cast at this ⊢
    linear_combination this
  have hnm : nK x (((m' + 1 : ℕ) : x.K) • E z) = B := by
    rw [Algebra.smul_def, closureSpectralNorm_mul, closure_norm_algebraMap, hpn _ hm, one_mul]
  have h3 : nK x (((m' + 1 : ℕ) : x.K) • E z) ^ D ≤ B ^ D / x.q := by rw [hmE, closure_norm_neg]; exact hsum
  rw [hnm] at h3
  have := h3
  have hpos : 0 < B ^ D := pow_pos hB0 D
  rw [le_div_iff₀ (by linarith)] at this
  nlinarith

end ArtinGaloisProofs.OpenSubgroupsBoundedIndex
