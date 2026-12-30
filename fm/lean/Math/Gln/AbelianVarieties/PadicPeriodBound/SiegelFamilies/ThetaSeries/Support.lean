import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.HalfShift
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSections.CharacterOrthogonality

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
open B Z
namespace D
variable {g : ℕ} {Ω : Mat ℂ g}

theorem half_ne (hF : Facts g) (hR : RieRow) (s : Sieg Ω) (y) : ∃ m, thetaConstantWithChar Ω (y + rr 2 m) ≠ 0 := by
  let S : AddSubgroup (Vr g) := AddSubgroup.ofSub {y | ∃ m, thetaConstantWithChar Ω (y + rr 2 m) ≠ 0} (by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 (theta_ne_zero_of_siegel hF s)
    exact ⟨x - rr 2 0, 0, by simpa using hx⟩) (by
    rintro y ⟨m, a⟩ y' ⟨m', b⟩
    have := hR g Ω s ![y + rr 2 m, y + rr 2 m, y' + rr 2 m', y' + rr 2 m']
    obtain ⟨h, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero (this.symm.trans_ne (by simp [Fin.prod_univ_four, a, b]))
    refine ⟨m - m' + iz h, ?_⟩
    convert right_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul k) 1 (Finset.mem_univ _)) using 2
    funext i
    simp [hd, rr]; ring)
  have c := continuous_thetaChar s 0
  rw [thetaChar_zero_eq_theta] at c
  have o : IsOpen (S : Set (Vr g)) := by
    change IsOpen {y | ∃ m, _}
    rw [Set.setOf_exists]
    exact isOpen_iUnion fun m => isOpen_ne_fun (c.comp (continuous_add_const _)) continuous_const
  have := IsClopen.eq_univ ⟨S.isClosed_of_isOpen o, o⟩ ⟨0, S.zero_mem⟩
  exact (this ▸ Set.mem_univ y : y ∈ (S : Set (Vr g)))

end D
theorem supRow_of (hS : Stk) (hR : RieRow) : SupRow := by
  intro g Ω s
  have hF := (hS.facts g).toFacts
  have A : ∀ x β, ∃ δ, Xv Ω x (β + δ + δ) ≠ 0 := fun x β => by
    obtain ⟨m, hm⟩ := D.half_ne hF hR s (x + ch β)
    have e : ch β + rr 2 m = rr 4 (iz β + m + m) := by funext i; simp [ch, rr, iz]; ring
    rw [add_assoc, e, rationalPoint_four_eq_char_add_intVector, ← add_assoc, theta_add_intVector₂ hF s, modFour_add_vector, modFour_add_vector, modFour_intLift] at hm
    exact ⟨m4 m, mul_ne_zero (exp_two_pi_I_ne_zero _) (right_ne_zero_of_mul hm)⟩
  refine fun x => ⟨A x, fun y => ⟨fun ⟨a, h⟩ => ?_, fun ⟨m, h⟩ => ⟨ee (RealAlternatingForm y (zr (4 • m)) / 2), funext fun β => by
    rw [sub_eq_iff_eq_add'.1 h]; exact per4 hF s β y m⟩⟩⟩
  obtain ⟨l, hl⟩ := hF.inj Ω s x y a (congrFun h)
  let ψ : (Fin (g + g) → ℤ) → ℂ := fun n => ee (RealAlternatingForm (rr 4 n) (zr l))
  have p1 : ∀ n n', ψ (n + n') = ψ n * ψ n' := fun n n' => by
    have : rr 4 (n + n') = rr 4 n + rr 4 n' := by funext i; simp [rr, add_div]
    simp only [ψ, this, symplecticForm_add_left₂, expTwoPiI_add₂]
  have p2 : ∀ n, ψ n ^ 4 = 1 := fun n => expCircle_pow_eq_one (n ⬝ᵥ StandardAlternatingMatrix₂ ℤ g *ᵥ l) (by rw [intVector_eq_rationalPoint_one, symplecticForm_rationalPoint]; push_cast; ring)
  have p3 : ∀ n, ψ n = ee (RealAlternatingForm (ch (m4 n)) (zr l)) := fun n => by
    simp only [ψ]
    rw [rationalPoint_four_eq_char_add_intVector, symplecticForm_add_left₂, expTwoPiI_add₂, symplecticForm_intCast, expTwoPiI_intCast₂, mul_one]
  have p0 : ψ 0 = 1 := mul_left_cancel₀ (exp_two_pi_I_ne_zero _ : ψ 0 ≠ 0) (by rw [← p1, add_zero, mul_one])
  obtain ⟨t, p4⟩ : ∃ t, ∀ n, ∃ d, ψ n * ψ d ^ 2 = t := ⟨a / (ee (RealAlternatingForm y (zr l) / 2) * (-1) ^ (fs l ⬝ᵥ sn l)), fun n => by
    obtain ⟨δ, k⟩ := A y (m4 n)
    have := congrFun h (m4 n + δ + δ)
    rw [sub_eq_iff_eq_add'.1 hl, Xv, thetaChar_add_intVector hF s] at this
    refine ⟨iz δ, ?_⟩
    rw [sq, ← mul_assoc, ← p1, ← p1, p3, modFour_add_vector, modFour_add_vector, modFour_intLift, ← mul_right_cancel₀ k this,
      mul_div_cancel_left₀ _ (mul_ne_zero (exp_two_pi_I_ne_zero _) (zpow_ne_zero _ (by norm_num)))]⟩
  have p5 : ∀ n, ψ n ^ 2 = t ^ 2 := fun n => by
    obtain ⟨d, rfl⟩ := p4 n
    linear_combination (-ψ n ^ 2) * p2 d
  have p6 : ∀ n, ψ n = t := fun n => by
    obtain ⟨d, e⟩ := p4 n
    rwa [p5 d, ← p5 0, p0, one_pow, mul_one] at e
  have p7 : ∀ i, (4 : ℤ) ∣ (StandardAlternatingMatrix₂ ℤ g *ᵥ l) i := fun i => by
    obtain ⟨k, hk⟩ := exists_int_of_exp_two_pi_I_eq_one ((p6 (Pi.single i 1)).trans ((p6 0).symm.trans p0))
    rw [intVector_eq_rationalPoint_one, symplecticForm_rationalPoint, single_dotProduct, one_mul, div_eq_iff (by norm_num)] at hk
    exact ⟨k, Int.cast_injective (α := ℝ) (hk.trans (by push_cast; ring))⟩
  have p8 : ∀ i, (4 : ℤ) ∣ l i := fun i => by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simpa [symplecticMatrix_mulVec_natAdd, fs, -Fin.natAdd_eq_addNat] using p7 (Fin.natAdd g k)
    · simpa [symplecticMatrix_mulVec_castAdd, sn, -Fin.natAdd_eq_addNat] using p7 (Fin.castAdd g k)
  choose m hm using p8
  exact ⟨m, hl.trans (congrArg zr (funext fun i => by simp [hm i]))⟩

end MumfordTateTateForms.LG.LevelRing
