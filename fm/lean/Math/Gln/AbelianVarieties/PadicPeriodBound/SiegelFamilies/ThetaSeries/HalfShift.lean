import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.FourTermRelation
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionRepresentations.Restriction

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
open AH B
namespace Z
variable {g : ℕ} {Ω : Mat ℂ g}

theorem realForm_add_right (x y z : Vr g) : RealAlternatingForm x (y + z) = RealAlternatingForm x y + RealAlternatingForm x z := by simp [RealAlternatingForm, mulVec_add]

theorem theta_add_intVector₂ (hF : Facts g) (s : Sieg Ω) (y) (l : Fin (g + g) → ℤ) :
    thetaConstantWithChar Ω (y + zr l) = ee (RealAlternatingForm y (zr l) / 2) * (-1) ^ (fs l ⬝ᵥ sn l) * thetaConstantWithChar Ω y := by
  have := congrFun (hF.per Ω s l) y
  rw [tr, Pi.smul_apply, smul_eq_mul] at this
  rw [mul_assoc, ← this, ← mul_assoc, ← expTwoPiI_add₂, symplecticForm_antisymm₃ y, neg_div, neg_add_cancel, expTwoPiI_zero, one_mul]

theorem thetaChar_add_intVector (hF : Facts g) (s : Sieg Ω) (β x) (l : Fin (g + g) → ℤ) :
    X0 Ω β (x + zr l) = ee (RealAlternatingForm x (zr l) / 2) * (-1) ^ (fs l ⬝ᵥ sn l) * ee (RealAlternatingForm (ch β) (zr l)) * X0 Ω β x := by
  rw [X0, tr, tr, add_right_comm, theta_add_intVector₂ hF s, realForm_add_right, symplecticForm_add_left₂, add_div, add_div, expTwoPiI_add₂, expTwoPiI_add₂]
  conv_rhs => rw [← add_halves (RealAlternatingForm (ch β) (zr l)), expTwoPiI_add₂]
  ring

theorem symplecticForm_rationalPoint (a b : ℕ) (m m' : Fin (g + g) → ℤ) : RealAlternatingForm (rr a m) (rr b m') = (m ⬝ᵥ StandardAlternatingMatrix₂ ℤ g *ᵥ m' : ℤ) / (a * b) := by
  rw [RealAlternatingForm, ← symplecticForm_map_intCast (S := ℝ)]
  simp only [dotProduct, mulVec, rr, map_apply, Finset.mul_sum, Int.cast_sum, Finset.sum_div, Int.cast_mul]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring
theorem intVector_eq_rationalPoint_one (m : Fin (g + g) → ℤ) : zr m = rr 1 m := by funext i; simp [zr, rr]
theorem expCircle_pow_eq_one {x : ℝ} {k : ℕ} (K : ℤ) (h : k * x = K) : ee x ^ k = 1 := by rw [← expTwoPiI_natCast_mul, h, expTwoPiI_intCast₂]

def m4 (n : Fin (g + g) → ℤ) : CharacteristicVector₂ (g + g) := fun i => (n i : ZMod 4)
theorem modFour_add_vector (n n' : Fin (g + g) → ℤ) : m4 (n + n') = m4 n + m4 n' := funext fun i => Int.cast_add (R := ZMod 4) _ _
theorem modFour_intLift (β : CharacteristicVector₂ (g + g)) : m4 (iz β) = β := funext fun i => (Int.cast_natCast (R := ZMod 4) _).trans (ZMod.natCast_zmod_val (n := 4) (β i))
theorem modFour_mulVec_congr (V : Mx g ℤ) {n n'} (h : m4 n = m4 n') : m4 (V *ᵥ n) = m4 (V *ᵥ n') := funext fun i => by
  have : ∀ j, (n j : ZMod 4) = n' j := congrFun h
  show ((_ : ℤ) : ZMod 4) = (_ : ℤ)
  simp [mulVec, dotProduct, this]
theorem rationalPoint_four_eq_char_add_intVector (n : Fin (g + g) → ℤ) : rr 4 n = ch (m4 n) + zr fun i => n i / 4 := funext fun i => by
  have h1 : (((m4 n i : ℕ) : ℤ)) = n i % 4 := ZMod.val_intCast (n := 4) _
  have h2 : (n i : ℝ) = ((m4 n i : ℕ) : ℤ) + 4 * (n i / 4 : ℤ) := by rw [h1]; norm_cast; omega
  simp only [rr, ch, zr, Pi.add_apply]
  rw [h2]
  push_cast
  ring
end Z
open Z

theorem trnRow_of (hS : Stk) : TrnRow := by
  intro g U hU
  have hF := (hS.facts g).toFacts
  obtain ⟨h, H⟩ := theta_symplectic_eq_smul_half_translate hF hU
  have u := (isUnit_iff_isUnit_det _).1 hU.isUnit
  have i1 : ∀ n, U *ᵥ (U⁻¹ *ᵥ n) = n := fun n => by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  let N := fun β : CharacteristicVector₂ (g + g) => U⁻¹ *ᵥ iz β + 2 • h
  have inj : Function.Injective fun β => m4 (N β) := fun β β' e => by
    simp only [N, modFour_add_vector, add_left_inj] at e
    simpa only [i1, modFour_intLift] using modFour_mulVec_congr U e
  refine ⟨Equiv.ofBijective _ inj.bijective_of_finite, fun β => ee (RealAlternatingForm (rr 2 h) (rr 4 (U⁻¹ *ᵥ iz β)) / 2) *
    (ee (RealAlternatingForm (ch (m4 (N β))) (zr fun i => N β i / 4) / 2) * (-1) ^ (fs (fun i => N β i / 4) ⬝ᵥ sn fun i => N β i / 4)), fun β => ⟨?_, fun δ => ⟨m4 (U⁻¹ *ᵥ iz δ), ?_⟩⟩,
    fun Ω v A a => ?_⟩
  · rw [mul_pow, mul_pow, ch_eq, intVector_eq_rationalPoint_one, symplecticForm_rationalPoint, symplecticForm_rationalPoint, ← zpow_natCast ((-1 : ℂ) ^ _), zpow_comm]
    generalize h ⬝ᵥ _ = K
    generalize iz _ ⬝ᵥ _ = K'
    rw [expCircle_pow_eq_one (2 * K) (by push_cast; ring), expCircle_pow_eq_one (4 * K') (by push_cast; ring)]
    norm_num
  · have := modFour_mulVec_congr U⁻¹ (n := iz (β + δ + δ)) (n' := iz β + iz δ + iz δ) (by simp only [modFour_add_vector, modFour_intLift])
    simp only [Equiv.ofBijective_apply, N, modFour_add_vector, this, mulVec_add]
    abel
  · obtain ⟨c, -, e⟩ := H Ω v A a
    refine ⟨c, ?_, fun β => ?_⟩
    · rw [sup, sup, Real.mul_iSup_of_nonneg (norm_nonneg _), ← (mulVec_surjective_iff_isUnit.2 (isSymplectic_intCast hU).isUnit).iSup_comp,
        ← (add_right_surjective (rr 2 h)).iSup_comp fun x => ‖c‖ * ‖thetaConstantWithChar v x‖]
      exact iSup_congr fun x => by rw [congrFun e x, Pi.smul_apply, tr, norm_smul, norm_mul, mo_norm, one_mul]
    · have := congrFun e (rr 4 (U⁻¹ *ᵥ iz β))
      have e2 : rr 4 (U⁻¹ *ᵥ iz β) + rr 2 h = rr 4 (N β) := funext fun i => by simp [rr, N]; ring
      rw [intCast_mulVec_divVector, i1, ← ch_eq, Pi.smul_apply, tr, e2, rationalPoint_four_eq_char_add_intVector (N β), theta_add_intVector₂ hF a.2.1] at this
      rw [nul, this, nul, smul_eq_mul, Equiv.ofBijective_apply]
      ring

theorem halfRow_of (hS : Stk) (hP : SupRow) : HalfRow := by
  intro g Ω s x y t t0 H
  have hF := (hS.facts g).toFacts
  choose δ hδ using (hP g Ω s x).1
  set X := Xv Ω x with hX
  set o := 0 + δ 0 + δ 0 with ho
  have xo : X o ≠ 0 := hδ 0
  have yo : y o ≠ 0 := fun e => by simpa [e, t0, xo] using H o o o o ⟨o + o, by abel⟩
  let r := fun i => y i * X o / (y o * X i)
  have R : ∀ i j k, X i ≠ 0 → X j ≠ 0 → X k ≠ 0 → (∃ d, i + j + k + o = d + d) → r i * r j * r k = 1 := fun i j k a b c e => by
    have h1 := H i j k o e
    have h2 := H o o o o ⟨o + o, by abel⟩
    simp only [r]
    field_simp
    apply mul_left_cancel₀ yo
    linear_combination X o ^ 3 * h1 - X i * X j * X k * h2
  have ro : r o = 1 := div_self (mul_ne_zero yo xo)
  have r2 : ∀ i, X i ≠ 0 → r i * r i = 1 := fun i a => by simpa [ro] using R i i o a a xo ⟨i + o, by abel⟩
  let σ := fun β => r (β + δ β + δ β)
  have rs : ∀ i, X i ≠ 0 → r i = σ i := fun i a => by
    have := R i _ o a (hδ i) xo ⟨i + δ i + o, by abel⟩
    simp only [σ]
    linear_combination (r (i + δ i + δ i) * r o) * r2 i a + r (i + δ i + δ i) * ro - r i * this
  have ad : ∀ β β', σ (β + β') = σ β * σ β' := fun β β' => by
    have := R _ _ _ (hδ β) (hδ β') (hδ (β + β')) ⟨β + β' + δ β + δ β' + δ (β + β') + δ 0, by rw [ho]; abel⟩
    simp only [σ]
    linear_combination (r (β + δ β + δ β) * r (β' + δ β' + δ β')) * r2 _ (hδ (β + β')) - r (β + β' + δ (β + β') + δ (β + β')) * this
  have : ∀ k, ∃ ε : ℤ, σ (m4 (Pi.single k 1)) = ee (ε / 2) := fun k => by
    rcases mul_self_eq_one_iff.1 (r2 _ (hδ (m4 (Pi.single k 1)))) with e | e
    · exact ⟨0, e.trans (by simp [expTwoPiI_zero])⟩
    · refine ⟨1, e.trans ?_⟩
      rw [ee, ← exp_pi_mul_I]
      congr 1
      push_cast
      ring
  choose ε hε using this
  have z : σ (m4 0) = ee (((0 : Fin (g + g) → ℤ) ⬝ᵥ ε : ℤ) / 2) := ro.trans (by simp [expTwoPiI_zero])
  have st : ∀ a b : Fin (g + g) → ℤ, σ (m4 a) = ee ((a ⬝ᵥ ε : ℤ) / 2) → σ (m4 b) = ee ((b ⬝ᵥ ε : ℤ) / 2) → σ (m4 (a + b)) = ee (((a + b) ⬝ᵥ ε : ℤ) / 2) :=
    fun a b h1 h2 => by rw [modFour_add_vector, ad, h1, h2, add_dotProduct, Int.cast_add, add_div, expTwoPiI_add₂]
  have ch' : ∀ β, σ β = ee ((iz β ⬝ᵥ ε : ℤ) / 2) := fun β => by
    conv_lhs => rw [← modFour_intLift β]
    rw [← Finset.univ_sum_single (iz β)]
    refine Finset.sum_induction _ (fun a => σ (m4 a) = ee ((a ⬝ᵥ ε : ℤ) / 2)) st z fun k _ => ?_
    rw [iz]
    induction (β k : ℕ) with
    | zero => simpa using z
    | succ j ih =>
      rw [Nat.cast_succ, Pi.single_add]
      exact st _ _ ih (by simpa using hε k)
  let m := -(StandardAlternatingMatrix₂ ℤ g *ᵥ ε)
  have k0 : ee (RealAlternatingForm x (zr (2 • m)) / 2) * (-1) ^ (fs (2 • m) ⬝ᵥ sn (2 • m) : ℤ) ≠ 0 := mul_ne_zero (exp_two_pi_I_ne_zero _) (zpow_ne_zero _ (by simp))
  refine ⟨m, y o / X o / (ee (RealAlternatingForm x (zr (2 • m)) / 2) * (-1) ^ (fs (2 • m) ⬝ᵥ sn (2 • m) : ℤ)), funext fun i => ?_⟩
  have e : ee (RealAlternatingForm (ch i) (zr (2 • m))) = σ i := by
    rw [ch', ch_eq, intVector_eq_rationalPoint_one, symplecticForm_rationalPoint, mulVec_smul, mulVec_neg, mulVec_mulVec, symplecticForm_mul_self_eq_neg_one, neg_mulVec, neg_neg, one_mulVec, dotProduct_smul]
    congr 1
    simp
    ring
  rw [Pi.smul_apply, smul_eq_mul, Xv, thetaChar_add_intVector hF s, e, mul_assoc _ (σ i), ← mul_assoc, div_mul_cancel₀ _ k0]
  change y i = _ * (_ * X i)
  by_cases a : X i = 0
  · simpa [a] using H i i i i ⟨i + i, by abel⟩
  · rw [← rs i a]
    simp only [r]
    field_simp

theorem shA_of (hS : Stk) : ShA := by
  intro g Ω s β x m
  have e : (8 : ℝ) • zr m = zr (4 • (2 • m)) := funext fun i => by simp [zr]; ring
  rw [smul_add, e, per4 (hS.facts g).toFacts s, ← e]
  congr 2
  simp only [RealAlternatingForm, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

end MumfordTateTateForms.LG.LevelRing
