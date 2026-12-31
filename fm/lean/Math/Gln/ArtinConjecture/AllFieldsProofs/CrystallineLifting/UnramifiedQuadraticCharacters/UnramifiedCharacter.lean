import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.UnramifiedQuadraticCharacters.CyclotomicField
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.DegreeCharacter

noncomputable section
namespace ArtinAllFieldsProofs.LubinTateCrystallineCharacter
open PadicHodge ArtinAllFieldsProofs.CrystallinePath PeriodModule.PadicExponentPower

variable {p : ℕ} [hp : Fact p.Prime]

theorem ex_half : ∃ c : Γ p → ℤ_[p], ∀ g ∈ H0 p, PeriodModule.UnramifiedAdditiveCharacter.nu g = -(2 * c g) := by
  classical
  refine ⟨fun g => if h : g ∈ H0 p then -(PeriodModule.UnramifiedDegreeDivisibility.nu_dvd H0_open isResidueDegree_unramifiedQuadratic_two g h).choose else 0, fun g hg => ?_⟩
  have := (PeriodModule.UnramifiedDegreeDivisibility.nu_dvd H0_open isResidueDegree_unramifiedQuadratic_two g hg).choose_spec
  simp only [dif_pos hg, mul_neg, neg_neg]
  simpa using this

theorem unr_exists (z : ℤ_[p]) (hz : (p : ℤ_[p]) ∣ z - 1) : ∃ u, IsUnr u ((z : ℚ_[p]) : Qp p) := by
  obtain ⟨c, hc⟩ := ex_half (p := p)
  set w : Qp p := ((z : ℚ_[p]) : Qp p) with hw
  have hw1 : ‖w - 1‖ ≤ ‖(p : Qp p)‖ := by
    obtain ⟨r, hr⟩ := hz
    have e : w - 1 = (p : Qp p) * algebraMap ℚ_[p] (Qp p) (r : ℚ_[p]) := by
      have := congrArg (fun y : ℤ_[p] => algebraMap ℚ_[p] (Qp p) (y : ℚ_[p])) hr
      simpa [hw] using this
    rw [e, norm_mul, PadicAlgCl.norm_extends]
    exact mul_le_of_le_one_right (norm_nonneg _) r.2
  have two : (2 : ℤ_[p]) ≠ 0 := two_ne_zero
  have cm : ∀ a ∈ H0 p, ∀ b ∈ H0 p, c (a * b) = c a + c b := fun a ha b hb => by
    have := PeriodModule.UnramifiedAdditiveCharacter.nu_mul a b
    rw [hc _ (mul_mem ha hb), hc a ha, hc b hb] at this
    exact mul_left_cancel₀ two (by linear_combination -this)
  have vn : ∀ y, ‖padicPower w y‖ = 1 := norm_padicPower hw1
  have v0 : ∀ y, padicPower w y ≠ 0 := fun y => norm_ne_zero_iff.1 (by rw [vn]; exact one_ne_zero)
  let u : Γ p → (Qp p)ˣ := fun g => Units.mk0 (padicPower w (c g)) (v0 _)
  have um : ∀ a ∈ H0 p, ∀ b ∈ H0 p, padicPower w (c (a * b)) = padicPower w (c a) * padicPower w (c b) := fun a ha b hb => by
    rw [cm a ha b hb, padicPower_add hw1]
  have near : ∀ k, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, g ∈ H0 p →
      ‖padicPower w (c g) - 1‖ ≤ ‖(p : Qp p)‖ ^ k := fun k => by
    obtain ⟨U, hU, h⟩ := PeriodModule.UnramifiedAdditiveCharacter.exists_open_subgroup_pow_dvd_nu (p := p) (k + 1)
    refine ⟨U, hU, fun g hg gH => norm_zpwr_sub_one_le hw1 ?_⟩
    have d : (p : ℤ_[p]) ^ k ∣ c g := by
      have d1 : (p : ℤ_[p]) ^ (k + 1) ∣ 2 * c g := by
        have := h g hg
        rw [hc g gH] at this
        exact (dvd_neg).1 this
      rcases eq_or_ne p 2 with rfl | ne
      · rw [show ((2 : ℕ) : ℤ_[2]) = 2 from Nat.cast_ofNat, pow_succ'] at d1
        rw [show ((2 : ℕ) : ℤ_[2]) = 2 from Nat.cast_ofNat]
        exact (mul_dvd_mul_iff_left two).1 d1
      · have u2 : IsUnit (2 : ℤ_[p]) := by
          rw [show (2 : ℤ_[p]) = ((2 : ℕ) : ℤ_[p]) from Nat.cast_ofNat.symm, PadicInt.isUnit_iff,
            PadicInt.norm_natCast_eq_one_iff]
          exact (Nat.coprime_primes hp.out Nat.prime_two).2 ne
        exact (pow_dvd_pow _ k.le_succ).trans ((u2.dvd_mul_left).1 d1)
    obtain ⟨y, hy⟩ := d
    rw [hy, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  have ct : ContinuousOn (fun g => padicPower w (c g)) (H0 p) :=
    PeriodModule.NearTrivialCharacterContinuity.continuousOn_of_close_to_one um (fun g _ => (vn _).le) near
  refine ⟨u, isLocalRep_diagonal_iff.2 ⟨H0_open, fun _ => ⟨fun a ha b hb => Units.ext ?_, ct⟩⟩, fun g hg h0 => Units.ext ?_,
    fun g hg hd => ?_, fun g _ => ?_⟩
  · exact um a ha b hb
  · have := hc g hg
    rw [PeriodModule.UnramifiedAdditiveCharacter.nu_in h0, eq_comm, neg_eq_zero, mul_eq_zero] at this
    show padicPower w (c g) = 1
    rw [this.resolve_left two, padicPower_zero hw1]
  · have := hc g hg
    rw [PeriodModule.UnramifiedPowerFrobenius.nu_frob hd, neg_inj] at this
    have e : c g = ((1 : ℕ) : ℤ_[p]) := mul_left_cancel₀ two (by push_cast at this ⊢; linear_combination -this)
    show padicPower w (c g) = w
    rw [e, padicPower_natCast hw1, pow_one]
  · have hm := padicPower_mem_adjoin hw1 (c g)
    exact (IntermediateField.adjoin_simple_le_iff.2 ((K0 p).algebraMap_mem (z : ℚ_[p]))) hm

end ArtinAllFieldsProofs.LubinTateCrystallineCharacter
