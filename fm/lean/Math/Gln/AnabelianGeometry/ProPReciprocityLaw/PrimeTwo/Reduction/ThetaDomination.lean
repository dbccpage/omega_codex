import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.TropicalTheta
import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Domination

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Tropical
open Matrix Family Reduction.Rosati Reduction.Fock Real Finset
open Forms.Siegel.Theta (e_eq_one_iff)

variable {K : Type} [NormedField K] (ι : ℂ →+* K) {g g' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
  {Ω' : Matrix (Fin g') (Fin g') ℂ} {B B' : Matrix (Fin (g + g)) (Fin (g + g)) ℚ}
  {f f' : (Fin (g + g) → ℝ) → ℂ}

variable (Ω B f) in
def HasLevel : Prop := f ∈ sections Ω B ∧ ∃ N ≠ 0, IsInvariant B N f

theorem HasLevel.mul (h : HasLevel Ω B f) (h' : HasLevel Ω B' f') : HasLevel Ω (B + B') (f * f') := by
  obtain ⟨⟨h, N, hN, H⟩, h', N', hN', H'⟩ := And.intro h h'
  exact ⟨SetLike.mul_mem_graded h h', N * N', mul_ne_zero hN hN', fun n => by
    rw [weyl_mul, H.of_dvd (dvd_mul_right ..), H'.of_dvd (dvd_mul_left ..)]⟩

theorem HasLevel.pow (h : HasLevel Ω B f) (k : ℕ) : HasLevel Ω (k • B) (f ^ k) :=
  ⟨SetLike.pow_mem_graded k h.1, h.2.imp fun _ H => ⟨H.1, fun n => by rw [weyl_pow, H.2]⟩⟩

protected theorem HasLevel.pullback (h : HasLevel Ω B f) {α} (hα : IsRationalHom Ω' Ω α) :
    HasLevel Ω' (αᵀ * B * α) (pullback α f) := by
  obtain ⟨⟨h, N, hN, H⟩, M, hM, H'⟩ := And.intro h (exists_nsmul_mulVec_eq α)
  exact ⟨pullback_mem_sections h hα, N * M, mul_ne_zero hN hM, H.pullback H'⟩

theorem hasLevel_weylTheta (hΩ : IsPeriodMatrix Ω) (a : Fin (g + g) → ℚ) :
    HasLevel Ω (riemannForm ℚ g) (weylTheta Ω a) := by
  obtain ⟨N, hN, m, hm⟩ := Reduction.exists_nsmul_eq_intCast a
  refine ⟨weyl_mem_sections (theta_mem_sections hΩ) _, 2 * N, by positivity, fun n => ?_⟩
  rw [weylTheta, ← intCast_comp_nsmul, weyl_intCast_weyl_theta, mul_smul, semicharacter_two_nsmul,
    smul_comm 2, intCast_comp_nsmul, mulVec_smul, dotProduct_smul, ← smul_dotProduct, hm, riemannForm_intCast]
  simp

theorem norm_pullback_weylTheta (α : Matrix (Fin (g + g)) (Fin (g' + g')) ℚ) (a : Fin (g + g) → ℚ)
    (x : Fin (g' + g') → ℚ) : ‖ι (pullback α (weylTheta Ω a) (toReal x))‖ = thetaAbs ι Ω (α *ᵥ x + a) := by
  rw [pullback_toReal]
  exact norm_weyl_toReal ..

theorem isTheta_esymm {N : ℕ} [NeZero N] (hf : f ∈ sections Ω (2 • riemannForm ℚ g))
    (hi : IsInvariant (2 • riemannForm ℚ g) N f) (j : ℕ) :
    IsTheta Ω (j * 2) 0 (∑ s ∈ powersetCard j (univ : Finset (Fin (g + g) → ZMod N)),
      ∏ r ∈ s, weyl (2 • riemannForm ℚ g) (toReal (Int.cast ∘ ZMod.cast ∘ r)) f) := by
  let W (n : Fin (g + g) → ℤ) := weyl (2 • riemannForm ℚ g) (toReal (Int.cast ∘ n))
  have add (m n) : W m (W n f) = W (m + n) f := by
    rw [weyl_weyl, phase_toReal, smul_mulVec, dotProduct_smul, riemannForm_intCast,
      e_eq_one_iff.2 ⟨n ⬝ᵥ riemannForm ℤ g *ᵥ m, by simp⟩, one_smul, ← map_add toReal]
    congr 3
    ext
    simp
  refine ⟨sum_mem fun s hs => ?_, fun m => ?_⟩
  · rw [← mem_powersetCard_univ.1 hs, mul_smul, ← sum_const]
    exact SetLike.prod_mem_graded _ _ _ fun r _ => weyl_mem_sections hf _
  · have one : semicharacter m ^ 2 = 1 := by
      rw [semicharacter, ← e_natCast_mul]
      exact e_eq_one_iff.2 ⟨-∑ i, m (Fin.castAdd g i) * m (Fin.natAdd g i), by push_cast; ring⟩
    rw [pow_mul', one, one_pow, zero_dotProduct, Rat.cast_zero, Forms.Siegel.e_zero, one_mul, one_smul, map_sum]
    refine sum_equiv (Equiv.addLeft (Int.cast ∘ m)).finsetCongr (by simp) fun s hs => ?_
    rw [← mem_powersetCard_univ.1 hs, mul_smul, weyl_prod, Equiv.finsetCongr_apply, Finset.prod_map]
    refine prod_congr rfl fun r _ => (add _ _).trans (apply_cast_add (W · f) (fun n l => ?_) m r)
    exact (add _ _).symm.trans (congrArg _ (by simp only [W, intCast_comp_nsmul, hi l]))

variable [IsUltrametricDist K]

theorem exists_pow_le_esymm {κ : Type} [Fintype κ] (u : κ → K) (i : κ) :
    ∃ j < Fintype.card κ, ‖u i‖ ^ (j + 1) ≤ ‖∑ s ∈ powersetCard (j + 1) univ, ∏ r ∈ s, u r‖ := by
  have pos := Fintype.card_pos_iff.2 ⟨i⟩
  obtain h₀ | h₀ := eq_or_ne (u i) 0
  · exact ⟨0, pos, by simp [h₀]⟩
  have zero : ∏ r, (1 + u r / -u i) = 0 := prod_eq_zero (mem_univ i) (by simp [h₀])
  rw [prod_one_add, sum_powerset, sum_range_succ', powersetCard_zero, sum_singleton, prod_empty,
    add_eq_zero_iff_eq_neg, card_univ] at zero
  obtain ⟨j, hj, H⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty (nonempty_range_iff.2 pos.ne')
    fun j => ∑ s ∈ powersetCard (j + 1) univ, ∏ r ∈ s, u r / -u i
  rw [zero, sum_congr rfl fun s hs => by rw [prod_div_distrib, prod_const, mem_powersetCard_univ.1 hs],
    ← sum_div, norm_div, norm_pow, norm_neg, norm_neg, norm_one, one_le_div (by positivity)] at H
  exact ⟨j, mem_range.1 hj, H⟩

theorem HasLevel.exists_isThetaAbs (h : HasLevel Ω (riemannForm ℚ g) f) :
    ∃ D ≠ 0, ∀ z, ∃ φ, IsThetaAbs ι Ω D 0 φ ∧ ‖ι (f (toReal z))‖ ^ D ≤ φ 0 z ∧
      ∀ x, ∃ n : Fin (g + g) → ℤ, φ 0 x ≤ ‖ι (f (toReal (x + Int.cast ∘ n)))‖ ^ D := by
  obtain ⟨hf, N, hN, hi⟩ := h.pow 2
  have : NeZero N := ⟨hN⟩
  let u (x) (r : Fin (g + g) → ZMod N) :=
    ι (weyl (2 • riemannForm ℚ g) (toReal (Int.cast ∘ ZMod.cast ∘ r)) (f ^ 2) (toReal x))
  have hu (x r) : ‖u x r‖ = ‖ι (f (toReal (x + Int.cast ∘ ZMod.cast ∘ r)))‖ ^ 2 := by
    rw [norm_weyl_toReal, Pi.pow_apply, map_pow, norm_pow]
  refine ⟨2 * (Fintype.card (Fin (g + g) → ZMod N)).factorial, by positivity, fun z => ?_⟩
  obtain ⟨j, hj, large⟩ := exists_pow_le_esymm (u z) 0
  obtain ⟨l, hl⟩ := Nat.dvd_factorial j.add_one_pos hj
  rw [hl]
  refine ⟨_, (IsThetaAbs.pow ⟨_, isTheta_esymm hf hi (j + 1), fun _ _ => rfl⟩ l).of_eq (by ring) (smul_zero _), ?_⟩
  simp only [weyl_apply_zero]
  simp only [Finset.sum_apply, Finset.prod_apply, map_sum, map_prod, pow_mul]
  refine ⟨pow_le_pow_left₀ (by positivity) (le_of_eq_of_le (by simp [hu]) large) _, fun x => ?_⟩
  obtain ⟨r, hr⟩ := Finite.exists_max fun r => ‖u x r‖
  refine ⟨ZMod.cast ∘ r, pow_le_pow_left₀ (norm_nonneg _)
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun s hs => ?_) _⟩
  rw [← hu, ← mem_powersetCard_univ.1 hs, ← prod_const, norm_prod]
  gcongr with i
  exact hr i

theorem exists_nine_pow_eq {D : ℕ} (hD : D ≠ 0) :
    ∃ i ≠ 0, ∃ k ≠ 0, ∃ l ≠ 0, l * D + 3 ^ i = (3 ^ k) ^ 2 := by
  obtain ⟨i, k, lt, H⟩ := (Set.finite_Iio D).exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => (3 ^ (k + 1)) ^ 2 % D) fun _ => Nat.mod_lt _ (by omega)
  replace lt : (3 ^ (i + 1)) ^ 2 < (3 ^ (k + 1)) ^ 2 := by gcongr; norm_num
  obtain ⟨l, hl⟩ := (Nat.modEq_iff_dvd' lt.le).1 H
  exact ⟨(i + 1) * 2, by omega, k + 1, by omega, l, by rintro rfl; omega, by rw [pow_mul, mul_comm]; omega⟩

variable (h₃ : ‖(3 : K)‖ = 1) (hΩ : IsPeriodMatrix Ω)
include h₃ hΩ

theorem HasLevel.exists_mul_exp_le (h : HasLevel Ω (riemannForm ℚ g) f) :
    ∃ i ≠ 0, ∃ k ≠ 0, ∃ E ≠ 0, ∀ z b x, ∃ n : Fin (g + g) → ℤ,
      ‖ι (f (toReal z))‖ ^ E * thetaAbs ι Ω (z + b) ^ 3 ^ i * exp (-tropicalTheta ι Ω (x + (3 : ℚ) ^ i • b)) ≤
        ‖ι (f (toReal (((3 : ℚ) ^ k)⁻¹ • (x + Int.cast ∘ n))))‖ ^ E * thetaSup ι Ω ^ 3 ^ i := by
  obtain ⟨D, hD, H⟩ := h.exists_isThetaAbs ι
  obtain ⟨i, hi, k, hk, l, hl, order⟩ := exists_nine_pow_eq hD
  refine ⟨i, hi, k * 2, by omega, D * l, by positivity, fun z b x => ?_⟩
  obtain ⟨φ, hφ, large, small⟩ := H z
  obtain ⟨n, hn⟩ := (((hφ.pow l).mul (((isThetaAbs_weylAbs ι hΩ).translate b).pow (3 ^ i))).of_eq
    (a := (3 : ℚ) ^ i • b) (by rw [mul_one, order]) (by simp)).exists_mul_exp_le h₃ hΩ hk z x
  obtain ⟨m, hm⟩ := small (((3 : ℚ) ^ (k * 2))⁻¹ • (x + Int.cast ∘ n))
  rw [show _ + Int.cast ∘ m = ((3 : ℚ) ^ (k * 2))⁻¹ • (x + Int.cast ∘ fun i => n i + 3 ^ (k * 2) * m i) by
    ext; simp; field_simp; ring] at hm
  rw [weylAbs_zero] at hn
  have := hφ.nonneg 0 z
  have := thetaAbs_nonneg ι (Ω := Ω) (z + b)
  refine ⟨_, le_trans ?_ (hn.trans (mul_le_mul ((pow_le_pow_left₀ (hφ.nonneg _ _) hm l).trans_eq (pow_mul ..).symm)
    (pow_le_pow_left₀ (thetaAbs_nonneg ..) (thetaAbs_le_thetaSup ι h₃ hΩ _) _)
    (pow_nonneg (thetaAbs_nonneg ..) _) (by positivity)))⟩
  rw [pow_mul, neg_div]
  gcongr
  exact div_le_self ((isTriadic_tropicalTheta ι h₃ hΩ).nonneg _) (one_le_pow₀ (by norm_num))

theorem div_pow_le_exp {k : ℕ} (hk : k ≠ 0) (z : Fin (g + g) → ℚ) :
    (thetaAbs ι Ω z / thetaSup ι Ω) ^ 9 ^ k ≤ exp (-tropicalTheta ι Ω ((3 : ℚ) ^ k • z)) := by
  have hc := thetaSup_pos ι h₃ hΩ
  refine (pow_le_pow_left₀ (div_nonneg (thetaAbs_nonneg ..) hc.le)
    ((div_le_iff₀' hc).2 (thetaAbs_le_exp ι h₃ hΩ hk z)) _).trans_eq ?_
  rw [← exp_nat_mul]
  exact congrArg exp (by push_cast; field_simp)

theorem exists_tropicalTheta_eq_zero :
    ∃ n : Fin (g + g) → ℤ, tropicalTheta ι Ω ((2⁻¹ : ℚ) • (Int.cast ∘ n)) = 0 := by
  have hc := thetaSup_pos ι h₃ hΩ
  have level := ((hasLevel_weylTheta hΩ 0).pullback (IsRationalHom.one.smul 2⁻¹)).pow 4
  rw [show 4 • (_ * _ * _) = riemannForm ℚ g by simp [-nsmul_eq_mul]; module] at level
  obtain ⟨i, hi, k, hk, E, hE, H⟩ := level.exists_mul_exp_le ι h₃ hΩ
  simp only [Pi.pow_apply, map_pow, norm_pow, norm_pullback_weylTheta, smul_mulVec, one_mulVec, add_zero,
    ← pow_mul] at H
  set c := thetaSup ι Ω
  obtain ⟨n, hn⟩ := (isPeriodic_thetaAbs ι Ω).exists_eq_divisionMax (2 * 3 ^ k) 0
  set M := divisionMax (2 * 3 ^ k) (thetaAbs ι Ω) 0
  have : c ∈ {s | s ^ (4 * E) * s ^ 3 ^ i * (s / c) ^ 9 ^ i ≤ M ^ (4 * E) * c ^ 3 ^ i} := by
    refine closure_minimal (Set.range_subset_iff.2 fun w => ?_) (isClosed_le (by fun_prop) continuous_const)
      ((isLUB_thetaSup ι h₃ hΩ).mem_closure (Set.range_nonempty _))
    obtain ⟨m, hm⟩ := H ((2 : ℚ) • w) (-w) 0
    have := thetaAbs_nonneg ι (Ω := Ω) w
    rw [inv_smul_smul₀ two_ne_zero, show (2 : ℚ) • w + -w = w by module, zero_add] at hm
    grw [← div_pow_le_exp ι h₃ hΩ hi, thetaAbs_neg] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (thetaAbs_nonneg ..)
      ((isPeriodic_thetaAbs ι Ω).le_divisionMax_of_mul_eq _ m fun _ => by simp; field_simp) _) (by positivity))
  rw [Set.mem_ofPred, div_self hc.ne', one_pow, mul_one, mul_le_mul_iff_left₀ (by positivity),
    pow_le_pow_iff_left₀ hc.le (hn ▸ thetaAbs_nonneg .. : 0 ≤ M) (by omega), ← one_le_div hc, ← hn] at this
  replace := (one_le_pow₀ this).trans (div_pow_le_exp ι h₃ hΩ hk _)
  rw [one_le_exp_iff, neg_nonneg] at this
  exact ⟨n, le_antisymm (le_of_eq_of_le (congrArg _ (by ext; simp; field_simp)) this)
    ((isTriadic_tropicalTheta ι h₃ hΩ).nonneg _)⟩

theorem exists_thetaAbs_eq_thetaSup :
    ∃ n : Fin (g + g) → ℤ, thetaAbs ι Ω ((6⁻¹ : ℚ) • (Int.cast ∘ n)) = thetaSup ι Ω := by
  obtain ⟨n, hn⟩ := exists_tropicalTheta_eq_zero ι h₃ hΩ
  obtain ⟨m, hm⟩ := (isPeriodic_thetaAbs ι Ω).exists_eq_divisionMax 3 ((2⁻¹ : ℚ) • (Int.cast ∘ n))
  rw [divisionMax_three ι h₃ hΩ, hn, neg_zero, zero_div, exp_zero, mul_one] at hm
  exact ⟨n + 2 • m, (congrArg _ (by ext; simp; ring)).trans hm⟩

end MainClauses.AnabelianReciprocity.ProP.Two.Tropical
