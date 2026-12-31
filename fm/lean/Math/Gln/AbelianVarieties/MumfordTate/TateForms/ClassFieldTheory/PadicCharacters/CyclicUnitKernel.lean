import Gln.AbelianVarieties.MumfordTate.TateForms.ClassFieldTheory.PadicCharacters.GaloisQuotient
import Gln.AbelianVarieties.MumfordTate.TateForms.ClassFieldTheory.PadicCharacters.PrincipalUnitsTorsionFree

open Complex
open scoped NumberField

namespace MumfordTateTateForms

theorem padicInt_norm_geom_sum_sub_le {p : ℕ} [Fact p.Prime] (u : ℤ_[p]) (m : ℕ) :
    ‖∑ i ∈ Finset.range m, u ^ i - m‖ ≤ ‖u - 1‖ := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp
  have e : ∑ i ∈ Finset.range m, u ^ i - m = ∑ i ∈ Finset.range m, (u ^ i - 1) := by
    simp [Finset.sum_sub_distrib]
  rw [e]
  obtain ⟨i, _, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (Finset.nonempty_range_iff.2 hpos.ne') (fun i => u ^ i - 1)
  exact hle.trans (padicInt_norm_pow_sub_one_le₄ u i)

theorem padicInt_eq_one_of_pow_of_norm_lt_norm_natCast {p : ℕ} [Fact p.Prime] {u : ℤ_[p]} {m : ℕ}
    (hlt : ‖u - 1‖ < ‖(m : ℤ_[p])‖) (h : u ^ m = 1) : u = 1 := by
  have hS : ∑ i ∈ Finset.range m, u ^ i ≠ 0 := by
    intro h0
    have := padicInt_norm_geom_sum_sub_le u m
    rw [h0, zero_sub, norm_neg] at this
    exact absurd hlt (not_lt.2 this)
  have : (∑ i ∈ Finset.range m, u ^ i) * (u - 1) = 0 := by rw [geom_sum_mul, h, sub_self]
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hS)

theorem padicInt_norm_pow_prime_sub_one_le {p : ℕ} [Fact p.Prime] {u : ℤ_[p]} (hu : ‖u - 1‖ ≤ (p : ℝ)⁻¹) :
    ‖u ^ p - 1‖ ≤ ‖u - 1‖ * (p : ℝ)⁻¹ := by
  rw [← geom_sum_mul, norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have e2 : ∑ i ∈ Finset.range p, u ^ i = (p : ℤ_[p]) + (∑ i ∈ Finset.range p, u ^ i - p) := by
    ring
  rw [e2]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [PadicInt.norm_p]
  · exact (padicInt_norm_geom_sum_sub_le u p).trans hu

theorem padicInt_eq_one_of_pow_of_norm_lt_inv_prime {p : ℕ} [Fact p.Prime] (k : ℕ) :
    ∀ u : ℤ_[p], ‖u - 1‖ < (p : ℝ)⁻¹ → 0 < k → u ^ k = 1 → u = 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro u hu hk h
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  by_cases hpk : p ∣ k
  · obtain ⟨k', rfl⟩ := hpk
    have hk' : 0 < k' := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
    have hup : u ^ p = 1 := ih k' (by nlinarith) (u ^ p)
      ((padicInt_norm_pow_sub_one_le₄ u p).trans_lt hu) hk' (by rw [← pow_mul]; exact h)
    exact padicInt_eq_one_of_pow_of_norm_lt_norm_natCast (by rwa [PadicInt.norm_p]) hup
  · have hm1 : ‖(k : ℤ_[p])‖ = 1 :=
      PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd (Fact.out)).2 hpk)
    refine padicInt_eq_one_of_pow_of_norm_lt_norm_natCast ?_ h
    rw [hm1]
    exact hu.trans (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp1))

theorem norm_sub_one_lt_inv_of_toZModPow_two {p : ℕ} [Fact p.Prime] (u : ℤ_[p])
    (h : PadicInt.toZModPow 2 u = 1) : ‖u - 1‖ < (p : ℝ)⁻¹ := by
  have hmem : u - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ 2} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, h, map_one, sub_self]
  have h2 := (PadicInt.norm_le_pow_iff_mem_span_pow _ 2).2 hmem
  refine h2.trans_lt ?_
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [zpow_neg, zpow_natCast]
  exact inv_strictAnti₀ (by positivity) (by nlinarith)

theorem toZModPow_pow_prime_pow_eq_one {p : ℕ} [Fact p.Prime] {u : ℤ_[p]} (hu : ‖u - 1‖ < 1) (ν : ℕ) :
    PadicInt.toZModPow ν (u ^ (p ^ ν)) = 1 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hinv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
  have key : ∀ k : ℕ, ‖u ^ (p ^ k) - 1‖ ≤ ((p : ℝ)⁻¹) ^ (k + 1) := by
    intro k
    induction k with
    | zero => simpa using padicInt_norm_le_inv_prime_of_lt_one₂ hu
    | succ k ih =>
      rw [pow_succ p k, pow_mul]
      have hle : ‖u ^ p ^ k - 1‖ ≤ (p : ℝ)⁻¹ :=
        ih.trans (pow_le_of_le_one (by positivity) hinv (by omega))
      calc ‖(u ^ p ^ k) ^ p - 1‖ ≤ ‖u ^ p ^ k - 1‖ * (p : ℝ)⁻¹ := padicInt_norm_pow_prime_sub_one_le hle
        _ ≤ ((p : ℝ)⁻¹) ^ (k + 1) * (p : ℝ)⁻¹ := mul_le_mul_of_nonneg_right ih (by positivity)
        _ = ((p : ℝ)⁻¹) ^ (k + 1 + 1) := (pow_succ _ _).symm
  have hmem : u ^ (p ^ ν) - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ ν} := by
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow]
    refine (key ν).trans ?_
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_pow_of_le_one (by positivity) hinv (by omega)
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hmem
  exact hmem

theorem exists_pow_ringEquiv_fixes_field (F' : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F'] (σ : ℂ ≃+* ℂ) :
    ∃ k : ℕ, 0 < k ∧ ∀ z ∈ F', (σ ^ k) z = z := by
  classical
  obtain ⟨θ, hθ, hfix⟩ := exists_integral_fixed_imp_fixes_field F'
  have hP0 : minpoly ℚ θ ≠ 0 := minpoly.ne_zero hθ
  have hroot : ∀ j : ℕ, (σ ^ j) θ ∈ ((minpoly ℚ θ).aroots ℂ).toFinset := by
    intro j
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
    refine ⟨hP0, ?_⟩
    have := Polynomial.aeval_algHom_apply ((σ ^ j : ℂ ≃+* ℂ) : ℂ →+* ℂ).toRatAlgHom θ
      (minpoly ℚ θ)
    exact this.trans (by rw [minpoly.aeval, map_zero])
  let f : ℕ → ((minpoly ℚ θ).aroots ℂ).toFinset := fun j => ⟨(σ ^ j) θ, hroot j⟩
  obtain ⟨i, j, hij, hfij⟩ := Finite.exists_ne_map_eq_of_infinite f
  have heq : (σ ^ i) θ = (σ ^ j) θ := congrArg Subtype.val hfij
  have key : ∀ a b : ℕ, a < b → (σ ^ a) θ = (σ ^ b) θ →
      ∃ k : ℕ, 0 < k ∧ ∀ z ∈ F', (σ ^ k) z = z := by
    intro a b hab h
    refine ⟨b - a, by omega, hfix _ ?_⟩
    apply (σ ^ a).injective
    have e : σ ^ b = σ ^ a * σ ^ (b - a) := by rw [← pow_add]; congr 1; omega
    have e2 : (σ ^ a) ((σ ^ (b - a)) θ) = (σ ^ b) θ := by
      rw [e]; rfl
    rw [e2]
    exact h.symm
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h heq
  · exact key j i h heq.symm

theorem isCyclic_ker_unitsMap_prime_sq (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    IsCyclic (ZMod.unitsMap (pow_dvd_pow p (by omega : 2 ≤ n + 2))).ker := by
  obtain rfl | hp2 := eq_or_ne p 2
  · set f := ZMod.unitsMap (pow_dvd_pow 2 (by omega : 2 ≤ n + 2)) with hf
    have hcop : Nat.Coprime 5 (2 ^ (n + 2)) := Nat.Coprime.pow_right _ (by norm_num)
    set u := ZMod.unitOfCoprime 5 hcop with hu_def
    have hu : u ∈ f.ker := by
      rw [MonoidHom.mem_ker]
      apply Units.ext
      show (ZMod.castHom (pow_dvd_pow 2 (by omega : 2 ≤ n + 2)) (ZMod (2 ^ 2))) ((u : ZMod (2 ^ (n + 2)))) = 1
      rw [hu_def, ZMod.coe_unitOfCoprime, map_natCast]
      decide
    have hcardG : Nat.card (ZMod (2 ^ (n + 2)))ˣ = 2 ^ (n + 1) := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime_pow Nat.prime_two (by omega), show n + 2 - 1 = n + 1 by omega]
      norm_num
    have hcardQ : Nat.card (ZMod (2 ^ 2))ˣ = 2 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
      decide
    have hrange : Nat.card f.range = 2 := by
      rw [MonoidHom.range_eq_top.2 (ZMod.unitsMap_surjective _), Subgroup.card_top, hcardQ]
    have hK : Nat.card f.ker = 2 ^ n := by
      have := Subgroup.card_mul_index f.ker
      rw [Subgroup.index_ker, hrange, hcardG] at this
      exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2) (this.trans (pow_succ 2 n))
    have hz : Nat.card (Subgroup.zpowers u) = 2 ^ n := by
      rw [Nat.card_zpowers, ← orderOf_units, hu_def, ZMod.coe_unitOfCoprime]
      simpa using ZMod.orderOf_five n
    have heq : Subgroup.zpowers u = f.ker :=
      Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).2 hu) (by rw [hK, hz])
    rw [← heq]
    infer_instance
  · haveI := ZMod.isCyclic_units_of_prime_pow p hp.out hp2 (n + 2)
    infer_instance

end MumfordTateTateForms
