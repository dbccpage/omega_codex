import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.FixedFieldValuation.ValueGroup

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.Disc
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.InertiaProjectiveLifting
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem inertiaFixed_mul_mem {H : Subgroup (padicInertiaSubgroup p)} {x y : PadicAlgebraicClosure p} (hx : x ∈ InertiaFixedElements₂ p H)
    (hy : y ∈ InertiaFixedElements₂ p H) : x * y ∈ InertiaFixedElements₂ p H := by
  intro σ hσ
  rw [map_mul, hx σ hσ, hy σ hσ]

theorem inertiaFixed_zpow_mem {H : Subgroup (padicInertiaSubgroup p)} {x : PadicAlgebraicClosure p} (hx : x ∈ InertiaFixedElements₂ p H) (m : ℤ) :
    x ^ m ∈ InertiaFixedElements₂ p H := by
  intro σ hσ
  rw [map_zpow₀, hx σ hσ]

theorem inertiaFixed_prime_mem (H : Subgroup (padicInertiaSubgroup p)) : (p : PadicAlgebraicClosure p) ∈ InertiaFixedElements₂ p H := by
  intro σ _
  exact map_natCast _ p

theorem norm_natCast_prime_padicAlgebraicClosure : ‖(p : PadicAlgebraicClosure p)‖ = (p : ℝ)⁻¹ := by
  have h := PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [map_natCast] at h
  rw [h, Padic.norm_p]

theorem real_zpow_pow_comm (a : ℝ) (z : ℤ) (n : ℕ) : (a ^ z) ^ n = (a ^ n) ^ z := by
  rw [← zpow_natCast, ← zpow_natCast a, ← zpow_mul, ← zpow_mul, mul_comm]

variable (p) in
theorem existsUniformizerFixedField_holds : ExistsUniformizerFixedField p := by
  intro H hH
  have := finite_inertia_quotient_of_isOpen H hH
  have hn0 : 0 < Nat.card (padicInertiaSubgroup p ⧸ H) := Nat.card_pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ y ∈ InertiaFixedElements₂ p H, y ≠ 0 ∧
      ‖y‖ ^ Nat.card (padicInertiaSubgroup p ⧸ H) = (p : ℝ) ^ (-(d : ℤ)) := by
    refine ⟨Nat.card (padicInertiaSubgroup p ⧸ H), hn0, p, inertiaFixed_prime_mem H, Nat.cast_ne_zero.2 hp.out.ne_zero, ?_⟩
    rw [norm_natCast_prime_padicAlgebraicClosure, inv_pow, zpow_neg, zpow_natCast]
  classical
  obtain ⟨hd0, π, hπ, hπ0, hπn⟩ := Nat.find_spec hex
  have hmin : ∀ r : ℕ, 0 < r → r < Nat.find hex → ¬ ∃ y ∈ InertiaFixedElements₂ p H, y ≠ 0 ∧
      ‖y‖ ^ Nat.card (padicInertiaSubgroup p ⧸ H) = (p : ℝ) ^ (-(r : ℤ)) :=
    fun r hr hrd h => Nat.find_min hex hrd ⟨hr, h⟩
  have hπpos : 0 < ‖π‖ := norm_pos_iff.2 hπ0
  refine ⟨π, hπ, hπpos, ?_, ?_⟩
  · have h1 : ‖π‖ ^ Nat.card (padicInertiaSubgroup p ⧸ H) < 1 := by
      rw [hπn]
      exact zpow_lt_one_of_neg₀ hp1 (by omega)
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hn0.ne').1 h1
  · intro x hx hx0
    obtain ⟨k, hk⟩ := exists_norm_pow_card_eq_zpow H hH hx hx0
    have hDpos : (0 : ℤ) < (Nat.find hex : ℤ) := by exact_mod_cast hd0
    have hr0 : 0 ≤ (-k) % (Nat.find hex : ℤ) := Int.emod_nonneg _ hDpos.ne'
    have hrD : (-k) % (Nat.find hex : ℤ) < (Nat.find hex : ℤ) := Int.emod_lt_of_pos _ hDpos
    have hkqr : -k = (Nat.find hex : ℤ) * ((-k) / (Nat.find hex : ℤ)) + (-k) % (Nat.find hex : ℤ) :=
      (Int.mul_ediv_add_emod (-k) _).symm
    generalize (-k) / (Nat.find hex : ℤ) = q at hkqr
    generalize (-k) % (Nat.find hex : ℤ) = r at hkqr hr0 hrD
    have hy : x * π ^ (-q) ∈ InertiaFixedElements₂ p H := inertiaFixed_mul_mem hx (inertiaFixed_zpow_mem hπ _)
    have hy0 : x * π ^ (-q) ≠ 0 := mul_ne_zero hx0 (zpow_ne_zero _ hπ0)
    have hyn : ‖x * π ^ (-q)‖ ^ Nat.card (padicInertiaSubgroup p ⧸ H) = (p : ℝ) ^ (-r) := by
      rw [norm_mul, mul_pow, norm_zpow, hk, real_zpow_pow_comm, hπn, ← zpow_mul, ← zpow_add₀ hp0.ne']
      congr 1
      linarith
    have hr : r = 0 := by
      by_contra hne
      have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hne)
      refine hmin r.toNat (by omega) (by omega) ⟨_, hy, hy0, ?_⟩
      rw [hyn, Int.toNat_of_nonneg hr0]
    refine ⟨q, ?_⟩
    have e : ‖x‖ ^ Nat.card (padicInertiaSubgroup p ⧸ H) = (‖π‖ ^ q) ^ Nat.card (padicInertiaSubgroup p ⧸ H) := by
      rw [hk, real_zpow_pow_comm, hπn, ← zpow_mul]
      congr 1
      rw [hr] at hkqr
      linarith
    exact (pow_left_inj₀ (norm_nonneg _) (zpow_nonneg (norm_nonneg _) _) hn0.ne').1 e

end
end AbsoluteGrothendieck.InertiaProjectiveLifting.Disc
