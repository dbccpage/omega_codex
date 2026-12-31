import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.ClassicalProperties
import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelHodgeLocus.SeparatingCharacteristics
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSections.StrictCauchySchwarz

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.B
variable {g : ℕ} {Ω : Mat ℂ g}

theorem exp_two_pi_I_ne_zero (x : ℝ) : ee x ≠ 0 := exp_ne_zero _
theorem exists_int_of_exp_two_pi_I_eq_one {x : ℝ} (h : ee x = 1) : ∃ k : ℤ, x = k := by
  obtain ⟨k, hk⟩ := exp_eq_one_iff.1 h
  refine ⟨k, ?_⟩
  have : (x : ℂ) = k := mul_left_cancel₀ two_pi_I_ne_zero (by rw [hk]; ring)
  exact_mod_cast this
theorem continuous_exp_two_pi_I : Continuous ee := by unfold ee; fun_prop
theorem thetaCharacteristic_zero : ch (0 : CharacteristicVector₂ (g + g)) = 0 := by funext i; simp [ch]
theorem X0_zero (β) : X0 Ω β 0 = nul Ω β := by simp [X0, tr, nul, RealAlternatingForm, expTwoPiI_zero]
theorem thetaVector_zero : Xv Ω 0 = nul Ω := funext X0_zero
theorem thetaChar_zero_eq_theta : X0 Ω 0 = thetaConstantWithChar Ω := by rw [X0, thetaCharacteristic_zero, translate_zero₂]
theorem theta_ne_zero_of_siegel (hF : Facts g) (h : Sieg Ω) : thetaConstantWithChar Ω ≠ 0 := fun z => by
  obtain ⟨x, hx⟩ := hF.big _ h
  norm_num [z] at hx
theorem exists_thetaChar_ne_zero (hF : Facts g) (h : Sieg Ω) (x) : ∃ β, X0 Ω β x ≠ 0 := by
  obtain ⟨β, hβ⟩ := hF.nz Ω h x
  exact ⟨β, mul_ne_zero (exp_two_pi_I_ne_zero _) hβ⟩
theorem cont2 (h : Sieg Ω) (β x) : ContinuousAt (fun q : Mat ℂ g × Vr g => X0 q.1 β q.2) (Ω, x) := by
  obtain ⟨H, h1, h2⟩ := h.exists_reg
  exact continuousAt_thetaCoordinate (by linarith) h2 β x
theorem continuous_thetaChar (h : Sieg Ω) (β) : Continuous (X0 Ω β) := continuous_iff_continuousAt.2 fun x =>
  (cont2 h β x).comp (f := fun y => (Ω, y)) (by fun_prop)
theorem continuousAt_thetaNull (h : Sieg Ω) (β) : ContinuousAt (fun u : Mat ℂ g => nul u β) Ω := by
  simp only [← X0_zero]
  exact (cont2 h β 0).comp (f := fun u => (u, (0 : Vr g))) (by fun_prop)

theorem intToRealVec_four_smul (l : Fin (g + g) → ℤ) : zr (4 • l) = (4 : ℝ) • zr l := by funext i; simp [zr]
theorem ch_eq (β : CharacteristicVector₂ (g + g)) : ch β = rr 4 (iz β) := by funext i; simp [ch, rr, iz]

theorem per4 (hF : Facts g) (h : Sieg Ω) (β x l) :
    X0 Ω β (x + zr (4 • l)) = ee (RealAlternatingForm x (zr (4 • l)) / 2) * X0 Ω β x := by
  have ev : Even (fs (4 • l) ⬝ᵥ sn (4 • l)) := by
    have e1 : fs (4 • l) = 4 • fs l := rfl
    rw [e1, smul_dotProduct]
    exact ⟨2 * (fs l ⬝ᵥ sn (4 • l)), by simp only [nsmul_eq_mul]; push_cast; ring⟩
  have e : tr (zr (4 • l)) (X0 Ω β) = X0 Ω β := by
    rw [X0, ← translate_comm_of_symplecticForm_int _ (ch_eq β ▸ symplecticForm_rationalPoint_smul (by norm_num) (iz β) l), hF.per Ω h, ev.neg_one_zpow, one_smul]
  have := congrFun e x
  rw [← this, tr, ← mul_assoc, ← expTwoPiI_add₂, symplecticForm_antisymm₃ x]
  simp [neg_div, expTwoPiI_zero]

theorem quarter (hF : Facts g) (y : Vr g) (hy : ∀ i, ∃ n : ℤ, y i = n / 4) :
    ∃ (β : CharacteristicVector₂ (g + g)) (ζ : ℂ), ∀ Ω, Sieg Ω → tr y (thetaConstantWithChar Ω) = ζ • X0 Ω β := by
  choose n hn using hy
  let β : CharacteristicVector₂ (g + g) := fun i => ⟨(n i % 4).toNat, by omega⟩
  let l : Fin (g + g) → ℤ := fun i => n i / 4
  have e : y = ch β + zr l := by
    funext i
    have a : n i = ((n i % 4).toNat : ℤ) + 4 * (n i / 4) := by omega
    have b := congrArg (Int.cast : ℤ → ℝ) a
    rw [Int.cast_add, Int.cast_natCast, Int.cast_mul] at b
    simp only [hn, Pi.add_apply, ch, zr, β, l]
    rw [b]; norm_num; ring
  refine ⟨β, (ee (RealAlternatingForm (zr l) (ch β) / 2))⁻¹ * (-1) ^ (fs l ⬝ᵥ sn l), fun Ω h => ?_⟩
  rw [mul_smul, X0, ← translate_smul₂, ← hF.per Ω h, tr_tr, inv_smul_smul₀ (exp_two_pi_I_ne_zero _), e]

theorem partial_divisor_sum_add (x y : Fin 4 → Vr g) (k) : hd (x + y) k = hd x k + hd y k := by
  fin_cases k <;> simp [hd] <;> module
theorem sum_realSymplectic_hadamard (x y : Fin 4 → Vr g) : ∑ k, RealAlternatingForm (x k) (y k) / 2 = ∑ k, RealAlternatingForm (hd x k) (hd y k) / 2 := by
  simp [Fin.sum_univ_four, hd, RealAlternatingForm, mulVec_add, mulVec_sub, mulVec_smul]
  ring

theorem rieCh (hF : Facts g) (hR : RieRow) (m : Fin 4 → CharacteristicVector₂ (g + g)) (hm : ∃ δ, m 0 + m 1 + m 2 + m 3 = δ + δ) :
    ∃ (κ : (Fin (g + g) → Fin 2) → ℂ) (μ : (Fin (g + g) → Fin 2) → Fin 4 → CharacteristicVector₂ (g + g)), ∀ Ω, Sieg Ω → ∀ x : Fin 4 → Vr g,
      ∏ k, X0 Ω (m k) (x k) = ∑ h, κ h * ∏ k, X0 Ω (μ h k) (hd x k) := by
  obtain ⟨δ, hδ⟩ := hm
  let c : Fin 4 → Vr g := fun k => ch (m k)
  have q : ∀ (h : Fin (g + g) → Fin 2) k i, ∃ n : ℤ, (hd c k + rr 2 (iz h)) i = n / 4 := fun h k i => by
    have a := congrArg Fin.val (congrFun hδ i)
    simp only [Pi.add_apply, Fin.val_add] at a
    obtain ⟨s, hs⟩ : ∃ s : ℕ, (m 0 i : ℕ) + m 1 i + m 2 i + m 3 i = 2 * s := ⟨((m 0 i : ℕ) + m 1 i + m 2 i + m 3 i) / 2, by omega⟩
    have b : ((m 0 i : ℕ) : ℝ) + (m 1 i : ℕ) + (m 2 i : ℕ) + (m 3 i : ℕ) = 2 * s := by exact_mod_cast hs
    refine ⟨![(s : ℤ), s - (m 2 i : ℕ) - (m 3 i : ℕ), s - (m 1 i : ℕ) - (m 3 i : ℕ), s - (m 1 i : ℕ) - (m 2 i : ℕ)] k + 2 * iz h i, ?_⟩
    fin_cases k <;> simp [hd, c, ch, rr] <;> linarith
  choose μ ζ hμ using fun h k => quarter hF _ (q h k)
  refine ⟨fun h => (2 ^ g)⁻¹ * ((-1 : ℂ) ^ (fs (iz h) ⬝ᵥ sn (iz h)) * ∏ k, ee (RealAlternatingForm (rr 2 (iz h)) (hd c k) / 2) * ζ h k), μ, fun Ω s x => ?_⟩
  have R := hR g Ω s (x + c)
  have e1 : ∏ k, X0 Ω (m k) (x k) = (∏ k, ee (RealAlternatingForm (hd c k) (hd x k) / 2)) * ∏ k, thetaConstantWithChar Ω ((x + c) k) := by
    rw [← expTwoPiI_sum, ← sum_realSymplectic_hadamard, expTwoPiI_sum, ← Finset.prod_mul_distrib]; rfl
  have t : (2 : ℂ) ^ g ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [e1, (eq_inv_mul_iff_mul_eq₀ t).2 R, mul_left_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [mul_assoc, mul_assoc, mul_left_comm (∏ k, ee _), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 2
  refine Finset.prod_congr rfl fun k _ => ?_
  have := congrFun (tr_tr (hd c k) (rr 2 (iz h)) (thetaConstantWithChar Ω)) (hd x k)
  rw [hμ h k Ω s] at this
  rw [partial_divisor_sum_add, mul_assoc]
  exact this

theorem dyadic {n : ℕ} {P : Set (Fin n → ℝ)} (c : IsClosed P) (h0 : ∀ l, zr (4 • l) ∈ P) (h : ∀ x, x + x ∈ P → x ∈ P) (x) : x ∈ P := by
  have a : ∀ (r : ℕ) l, ((1 / 2 : ℝ) ^ r) • zr (4 • l) ∈ P := fun r l => by
    induction r with
    | zero => simpa using h0 l
    | succ r ih => refine h _ ?_; convert ih using 1; rw [← add_smul]; congr 1; ring
  refine c.mem_of_tendsto (b := Filter.atTop) (f := fun r : ℕ => ((1 / 2 : ℝ) ^ r) • zr (4 • fun i => ⌊x i / 4 * 2 ^ r⌋)) ?_ (.of_forall fun r => a r _)
  refine tendsto_pi_nhds.2 fun i => ?_
  have t : Filter.Tendsto (fun r : ℕ => x i - 4 * (1 / 2 : ℝ) ^ r) Filter.atTop (nhds (x i)) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul 4).const_sub (x i)
  have u : ∀ r : ℕ, (1 / 2 : ℝ) ^ r * 2 ^ r = 1 := fun r => by rw [← mul_pow]; norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le t tendsto_const_nhds (fun r => ?_) fun r => ?_
  all_goals
    have p : (0 : ℝ) < (1 / 2) ^ r := by positivity
    have e : (((1 / 2 : ℝ) ^ r) • zr (4 • fun i => ⌊x i / 4 * 2 ^ r⌋)) i = (1 / 2) ^ r * (4 * ⌊x i / 4 * 2 ^ r⌋) := by simp [zr]
    have f1 := mul_le_mul_of_nonneg_left (Int.floor_le (x i / 4 * 2 ^ r)) p.le
    have f2 := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one (x i / 4 * 2 ^ r)).le p.le
    have f3 : (1 / 2 : ℝ) ^ r * (x i / 4 * 2 ^ r) = x i / 4 := by rw [mul_left_comm, u, mul_one]
    simp only [e]
    linarith

end MumfordTateTateForms.LG.LevelRing.B
