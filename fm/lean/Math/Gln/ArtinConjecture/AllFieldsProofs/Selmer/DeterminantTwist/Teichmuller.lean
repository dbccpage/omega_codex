import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UniversalSolutionDeterminant
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

section gen
variable {R : Type} [CommRing R] [IsLocalRing R] [Fintype (ResidueField R)]

theorem teich_card_unit : IsUnit ((Fintype.card (ResidueField R) - 1 : ℕ) : R) := by
  rw [← residue_ne_zero_iff_isUnit, map_natCast]
  have h2 : 1 ≤ Fintype.card (ResidueField R) := Fintype.card_pos
  rw [Nat.cast_sub h2, FiniteField.cast_card_eq_zero, Nat.cast_one]
  simp

theorem teich_card_ne : Fintype.card (ResidueField R) - 1 ≠ 0 := by
  have : 1 < Fintype.card (ResidueField R) := Fintype.one_lt_card
  omega

theorem teich_unique {a b : R} (ha : a ^ (Fintype.card (ResidueField R) - 1) = 1)
    (hb : b ^ (Fintype.card (ResidueField R) - 1) = 1) (hab : a - b ∈ maximalIdeal R) : a = b := by
  have hk := teich_card_ne (R := R)
  have e : residue R b = residue R a := by
    have := (residue_eq_zero_iff (a - b)).2 hab
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  have hau : residue R a ≠ 0 := by
    rw [residue_ne_zero_iff_isUnit]
    refine isUnit_iff_exists_inv.2 ⟨a ^ (Fintype.card (ResidueField R) - 1 - 1), ?_⟩
    rw [← pow_succ', Nat.sub_add_cancel (by omega), ha]
  have hsum : IsUnit (∑ i ∈ Finset.range (Fintype.card (ResidueField R) - 1),
      a ^ i * b ^ (Fintype.card (ResidueField R) - 1 - 1 - i)) := by
    rw [← residue_ne_zero_iff_isUnit, map_sum]
    simp only [map_mul, map_pow, e]
    rw [Finset.sum_congr rfl (g := fun _ => residue R a ^ (Fintype.card (ResidueField R) - 1 - 1)) (fun i hi => by
      rw [← pow_add]; congr 1; have := Finset.mem_range.1 hi; omega)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine mul_ne_zero ?_ (pow_ne_zero _ hau)
    have := teich_card_unit (R := R)
    rw [← residue_ne_zero_iff_isUnit, map_natCast] at this
    exact this
  have h0 : (∑ i ∈ Finset.range (Fintype.card (ResidueField R) - 1),
      a ^ i * b ^ (Fintype.card (ResidueField R) - 1 - 1 - i)) * (a - b) = 0 := by
    rw [geom_sum₂_mul, ha, hb, sub_self]
  exact sub_eq_zero.1 ((hsum.mul_right_eq_zero).1 h0)

theorem teich_exists [HenselianRing R (maximalIdeal R)] {a : R} (ha : IsUnit a) :
    ∃ b : R, b ^ (Fintype.card (ResidueField R) - 1) = 1 ∧ b - a ∈ maximalIdeal R := by
  have hk := teich_card_ne (R := R)
  have h1 : Polynomial.eval a (Polynomial.X ^ (Fintype.card (ResidueField R) - 1) - Polynomial.C 1) ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp [FiniteField.pow_card_sub_one_eq_one _ ((residue_ne_zero_iff_isUnit a).2 ha)]
  have h2 : IsUnit (Ideal.Quotient.mk (maximalIdeal R)
      (Polynomial.eval a (Polynomial.derivative (Polynomial.X ^ (Fintype.card (ResidueField R) - 1) - Polynomial.C 1)))) := by
    refine IsUnit.map _ ?_
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact (teich_card_unit (R := R)).mul (ha.pow _)
  obtain ⟨b, hb, hba⟩ := HenselianRing.is_henselian (I := maximalIdeal R)
    (Polynomial.X ^ (Fintype.card (ResidueField R) - 1) - Polynomial.C 1) (Polynomial.monic_X_pow_sub_C _ hk) a h1 h2
  refine ⟨b, ?_, hba⟩
  have := hb.eq_zero
  simpa [sub_eq_zero] using this

end gen

variable {p : ℕ} [Fact p.Prime] {E : PField p}

theorem teich_split (L : Dom E) {T : Type} [Group T] [TopologicalSpace T] (χ₀ : T → L) (hmul : ∀ g h, χ₀ (g * h) = χ₀ g * χ₀ h)
    (hone : χ₀ 1 = 1) (hcont : IsCont L χ₀) :
    ∃ ω : T → L, (∀ g h, ω (g * h) = ω g * ω h) ∧ ω 1 = 1 ∧ IsCont L ω ∧ (∀ g, χ₀ g * ω g⁻¹ - 1 ∈ maximalIdeal L) ∧
      ∀ g, χ₀ g - 1 ∈ maximalIdeal L → ω g = 1 := by
  classical
  let _ : Fintype (ResidueField L) := Fintype.ofFinite _
  have hinv : ∀ g, χ₀ g * χ₀ g⁻¹ = 1 := fun g => by rw [← hmul, mul_inv_cancel, hone]
  have hunit : ∀ g, IsUnit (χ₀ g) := fun g => isUnit_iff_exists_inv.2 ⟨_, hinv g⟩
  choose τ hτ hτa using fun g => teich_exists (R := L) (hunit g)
  have key : ∀ g b, b ^ (Fintype.card (ResidueField L) - 1) = 1 → b - χ₀ g ∈ maximalIdeal L → τ g = b := fun g b hb hbm =>
    teich_unique (hτ g) hb (by
      have := sub_mem (hτa g) hbm
      rwa [sub_sub_sub_cancel_right] at this)
  refine ⟨τ, fun g h => ?_, ?_, ?_, fun g => ?_, fun g hg => ?_⟩
  · refine key _ _ (by rw [mul_pow, hτ, hτ, one_mul]) ?_
    have : τ g * τ h - χ₀ (g * h) = (τ g - χ₀ g) * τ h + χ₀ g * (τ h - χ₀ h) := by rw [hmul]; ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ (hτa g)) (Ideal.mul_mem_left _ _ (hτa h))
  · exact key _ _ (one_pow _) (by rw [hone, sub_self]; exact zero_mem _)
  · obtain ⟨N, -, -, hN⟩ := hcont
    refine ⟨⊤, Module.Finite.fg_top, fun _ => Submodule.mem_top, fun n t => ?_⟩
    filter_upwards [hN 1 t] with t' ht'
    have hmem : χ₀ t' - χ₀ t ∈ (Ring.jacobson L) ^ 1 • (⊤ : Submodule L L) := Submodule.smul_mono le_rfl le_top ht'
    rw [Ideal.smul_eq_mul, Ideal.mul_top, pow_one, ringJacobson_eq_maximalIdeal] at hmem
    have e : τ t' = τ t := key _ _ (hτ t) (by
      have : τ t - χ₀ t' = (τ t - χ₀ t) - (χ₀ t' - χ₀ t) := by ring
      rw [this]; exact sub_mem (hτa t) hmem)
    rw [e, sub_self]; exact zero_mem _
  · have : χ₀ g * τ g⁻¹ - 1 = χ₀ g * (τ g⁻¹ - χ₀ g⁻¹) + (χ₀ g * χ₀ g⁻¹ - 1) := by ring
    rw [this, hinv, sub_self, add_zero]
    exact Ideal.mul_mem_left _ _ (hτa _)
  · refine key _ _ (one_pow _) ?_
    have := neg_mem hg
    rwa [neg_sub] at this

end ArtinAllFieldsProofs.UniversalSolutionDeterminant
