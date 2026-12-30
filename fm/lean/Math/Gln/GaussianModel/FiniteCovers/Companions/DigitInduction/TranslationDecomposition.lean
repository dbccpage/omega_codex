import Gln.GaussianModel.FiniteCovers.Companions.DigitInduction.MidpointTopDigit
import Gln.GaussianModel.FiniteCovers.Companions.DigitInduction.BlindCoordinateRemoval
import Gln.GaussianModel.FiniteCovers.Companions.PolynomialCoefficients

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Ladder
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology Matrix MeasureTheory Real
open FiniteCoverTheory.Rigid hiding push
open Integers (window placesOver PrimePlace)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : SlidingFunctions.Tower D Z} {ℓ : ℕ} [Fact ℓ.Prime]
  (B : Box T ℓ)

theorem exists_colours (l : Fin B.M.D) : ∃ (a C : ℝ) (k : ℕ), |a| ≤ C ∧ (∀ z, ‖B.M.ρ (Z.phase z) *ᵥ B.x‖ ≤ C) ∧ ∀ γ > 0, γ ≤ 2⁻¹ → ∀ ξ,
    ∃ O ⊆ unitBand Z ξ, MeasurableSet O ∧ γ ^ k ≤ volume.real O ∧ ∀ z ∈ O, ‖a • B.M.ρ (Z.phase z) *ᵥ B.x - Pi.single l 1‖ ≤ C * γ := by
  obtain ⟨g, eg⟩ := B.basis l
  obtain ⟨Z', _, q, Q, one, big, -, lip⟩ := B.M.exists_linear
  obtain ⟨k, vol⟩ := Linear.le_volume_colours Z'
  refine ⟨exp (B.M.β * Z.pos g), max _ (max Q (B.M.D * Q * ‖B.x‖)), k, le_max_left .., fun z => ?_, fun γ p half ξ => ?_⟩
  · refine le_max_of_le_right (le_max_of_le_right ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (abs_dot_le ..).trans ?_))
    gcongr; exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (big ..).trans (by rw [Z.pos_phase]; simp)
  have ms : MeasurableSet {z | Z'.pos z ∈ Set.Ico ξ (ξ + 1) ∧ dist (Z'.phase z) (Z'.phase (q g)) < γ} :=
    (band_measurableSet Z' _).inter (Z'.continuous_phase.measurable measurableSet_ball)
  have sub : q ⁻¹' {z | Z'.pos z ∈ Set.Ico ξ (ξ + 1) ∧ dist (Z'.phase z) (Z'.phase (q g)) < γ} ⊆ unitBand Z ξ := fun z m => by simpa [unitBand] using m.1
  refine ⟨_, sub, q.measurePreserving.measurable ms, ?_, fun z m => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
  · refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top_of_subset sub (by simp))).1 ?_
    rw [q.measurePreserving.measure_preimage ms.nullMeasurableSet]
    exact le_of_eq_of_le (by simp) (vol _ _ p half _ measurableSet_Ico)
  have e : exp (B.M.β * Z.pos g) • B.M.ρ (Z.phase z) *ᵥ B.x = B.M.ρ (Z.phase (z * g⁻¹)) *ᵥ Pi.single l 1 := by
    rw [← eg, B.M.ρ_eq_smul g, smul_mulVec, mulVec_smul, mulVec_mulVec, ← map_mul, ← map_mul, inv_mul_cancel_right]
  have d : dist (q (Z.phase (z * g⁻¹))) 1 ≤ γ := le_of_eq_of_le (by
    rw [← dist_mul_right (Z'.phase (q z)) _ (Z'.phase (q g)⁻¹), ← map_mul Z'.phase, ← map_mul Z'.phase, mul_inv_cancel, map_one, Z.phase_apply, Z'.phase_apply]
    simp) m.2.le
  refine le_of_eq_of_le ?_ ((lip (Z.phase (z * g⁻¹)) (by rw [Z.pos_phase]; simp) i l).trans (by gcongr; simp))
  rw [e, mulVec_single_one]; simp only [Pi.sub_apply, Matrix.sub_apply, col_apply, Pi.single_apply, Matrix.one_apply, norm_eq_abs]

theorem eventually_null : ∀ᶠ ξ in atTop, ∀ {z H t η} {c : ℤ}, (∀ g, Small B.E H g → ‖((t * g : ℝ) : UnitAddCircle)‖ ≤ H⁻¹) → ξ ≤ Z.pos z →
    B.r * exp (B.a * (Z.pos z + 1)) ≤ H → |(c : ℝ)| * H⁻¹ ≤ η → Null B η z ((c * t) • B.M.ρ z *ᵥ B.x) := by
  filter_upwards [eventually_primes B.weil.small] with ξ small z H t η c rep far large le
  filter_upwards [SlidingFunctions.Box.ae_window D 1 (Z.pos z), SlidingFunctions.Box.window_ae (Q := fun ω => T.InClass ω.1 (T.θ ω)) (Packets.ae_inClass T)] with ω m i
  have one : (1 : ℝ) ≤ ω.1 := mod_cast ω.1.2.one_le
  rw [B.M.val_smul, B.M.val_mulVec, inv_mul_cancel_right, mul_assoc, ← zsmul_eq_mul, AddCircle.coe_zsmul]
  grw [norm_zsmul_le, rep _ ((small ω.1 (far.trans m.1) _ i 1 one_pos).mono (le_trans ?_ large) |> (pow_one (T.θ ω) ▸ ·)), ← le, Int.norm_eq_abs]
  rw [mul_one, exp_nat_mul]; gcongr
  exact (sqrt_le_self_iff.2 (.inr one)).trans ((log_le_iff_le_exp (by positivity)).1 m.2.le)

theorem norm_term_le {p i : ℕ} {Q} {θ : Z} {C t : ℝ} (w : IsWeilPoly B.r B.a p Q) (q : 0 < p) (e : Z.pos θ = log p) (l : i ≤ Q.natDegree)
    (b : ∀ z, ‖B.M.ρ (Z.phase z) *ᵥ B.x‖ ≤ C) (z) :
    ‖((-Q.coeff i : ℤ) * t) • B.M.ρ (z * θ ^ i) *ᵥ B.x‖ ≤ 2 ^ B.r * C * |t * (Q.coeff 0 * exp (B.M.β * Z.pos z))| := by
  have k : exp (B.M.β * Z.pos (z * θ ^ i)) = exp (B.M.β * Z.pos z) * (√p ^ B.a) ^ i := by
    rw [sqrt_eq_rpow, rpow_def_of_pos (by positivity), ← exp_nat_mul, ← exp_nat_mul, ← exp_add]; simp [e, B.β_eq]; ring
  rw [B.M.ρ_eq_smul, smul_mulVec, _root_.norm_smul, _root_.norm_smul, norm_of_nonneg (exp_nonneg _), k]
  simp only [norm_eq_abs, abs_mul, Int.cast_neg, abs_neg, abs_exp, w.abs_coeff_zero]
  grw [b, w.abs_coeff_le, ← pow_sub_mul_pow _ l]
  · exact le_of_eq (by ring)
  · have := (norm_nonneg _).trans (b z); positivity

theorem mid_colours (l : Fin B.M.D) : ∃ (C : ℝ) (k P : ℕ), ∀ᶠ ξ in atTop, ∀ M ≥ (2 : ℕ), ∃ O ⊆ unitBand Z ξ, MeasurableSet O ∧
    (M : ℝ)⁻¹ ^ k ≤ volume.real O ∧ ∀ (N) [NeZero N] (price h n) (X : ℝ), M ≤ X → ℓ ^ N ≤ X → 2 ^ B.r * exp (B.a * ((B.r + 1) * (ξ + 1) + 1)) ≤ X →
      X ^ P ≤ ℓ ^ n → ∀ z ∈ O, ∀ᵐ ω ∂window D 1 ξ, mid T (B.Y price N 0 (n + 1)) (top B.R (l + 1) n) h z ω ≤
        mid T (B.Y price N 0 (n + 1)) (top B.R l n) h z ω + C * (M : ℝ)⁻¹ ^ (3⁻¹ : ℝ) + C * M * spread T (B.Y price N 0 (n + 1)) B.r h z ω := by
  obtain ⟨a, C, k, la, bound, colours⟩ := exists_colours B l
  obtain ⟨C₀, p₀, point⟩ := mid_top B
  have := B.weil.field; have pC := (abs_nonneg _).trans la; have pℓ := base_pos (ℓ := ℓ)
  obtain ⟨P, rep⟩ := exists_represent B.E
  obtain ⟨C₁, p₁, p₂, p₃⟩ : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ 2 * C ≤ C₁ ∧ 2 ^ B.r * C * (C + 1) ≤ C₁ := ⟨max 1 (max (2 * C) (2 ^ B.r * C * (C + 1))), by simp⟩
  refine ⟨C₀ * (C₁ ^ (3⁻¹ : ℝ) + 1), k, 9 * P + 9, ?_⟩
  filter_upwards [eventually_null B, eventually_primes B.weil.poly, eventually_ge_atTop 0] with ξ null poly pξ M two
  have two' : (2 : ℝ) ≤ M := mod_cast two
  obtain ⟨O, sub, ms, vol, near⟩ := colours (M : ℝ)⁻¹ (by positivity) (by gcongr) ξ
  refine ⟨O, sub, ms, vol, fun N _ price h n X MX NX big small z mem => ?_⟩
  filter_upwards [SlidingFunctions.Box.ae_window D 1 ξ, SlidingFunctions.Box.window_ae (Q := fun ω => T.InClass ω.1 (T.θ ω)) (Packets.ae_inClass T)] with ω m cls
  obtain ⟨Q, weil, obeys⟩ := poly ω.1 m.1
  obtain ⟨z₁, z₂⟩ := sub mem
  have one : 1 ≤ X := by linarith
  have pP := Integers.log_prime_pos ω.1
  have coeff (i) : |(Q.coeff i : ℝ)| ≤ X := (weil.abs_coeff_le_pow ω.1.2.one_le i).trans <| le_trans (by
    rw [← exp_log (x := ω.1) (mod_cast ω.1.2.pos), ← exp_nat_mul, Nat.cast_mul, mul_assoc]; gcongr _ * exp (_ * ?_); nlinarith [m.2]) big
  have size : exp (B.M.β * Z.pos z) ≤ X := ((le_mul_of_one_le_left (exp_nonneg _) (one_le_pow₀ one_le_two)).trans big).trans'
    (by rw [B.β_eq, div_mul_comm, mul_comm]; gcongr; nlinarith)
  have ne : (Q.coeff 0 : ℝ) ≠ 0 := abs_pos.1 (by rw [weil.abs_coeff_zero]; have := ω.1.2.pos; positivity)
  set μ := Q.coeff 0 * exp (B.M.β * Z.pos z) with hμ
  have : μ ≠ 0 := by positivity
  obtain ⟨t, close, zero⟩ := rep (X ^ 9) ((two'.trans MX).trans (le_self_pow₀ one (by simp))) 0 (a * ℓ ^ n / (M * μ))
  simp only [AddMonoidHom.zero_apply, dist_zero_right] at zero
  replace close : |M * (t * μ) - a * ℓ ^ n| ≤ ℓ ^ n / M :=
    calc _ = |M * μ * (t - a * ℓ ^ n / (M * μ))| := by congr 1; field_simp
      _ ≤ X * (X * X) * (X ^ 9) ^ P := by grw [abs_mul, close, hμ, abs_mul, abs_mul, Nat.abs_cast, abs_exp, MX, coeff, size]
      _ ≤ X ^ (9 * P + 4) / M := by grw [MX]; exact le_of_eq (by field_simp; ring)
      _ ≤ _ := by grw [← small]; gcongr; norm_num
  have silent {i} (l : i ≤ B.r) {c : ℤ} (b : |(c : ℝ)| ≤ X * X) : Null B (X ^ 7)⁻¹ (z * T.θ ω ^ i) ((c * t) • B.M.ρ (z * T.θ ω ^ i) *ᵥ B.x) := by
    refine null zero ?_ (le_trans ?_ (big.trans (le_self_pow₀ one (by simp)))) (by grw [b]; exact le_of_eq (by field_simp)) <;>
      rw [Z.pos_mul, Z.pos_pow, T.pos_θ]
    · exact le_add_of_le_of_nonneg z₁ (by positivity)
    · grw [z₂.le, m.2.le, l]; gcongr ?_ * exp (_ * ?_); exacts [mod_cast Nat.lt_two_pow_self.le, by linarith]
  have sum : (M : ℝ) • ∑ i ∈ .range Q.natDegree, ((-Q.coeff (i + 1) : ℤ) * t) • B.M.ρ (z * T.θ ω ^ (i + 1)) *ᵥ B.x =
      ((M * Q.coeff 0 : ℤ) * t) • B.M.ρ z *ᵥ B.x := by
    have := (obeys _ cls).sum_eq B.injective z
    rw [Finset.sum_range_succ', pow_zero, mul_one, add_eq_zero_iff_eq_neg] at this
    simp only [Int.cast_neg, mul_comm _ t, mul_smul, neg_smul, ← Finset.smul_sum, Finset.sum_neg_distrib, this, Int.cast_mul, Int.cast_natCast]; module
  refine (point N price h (e := Q.natDegree) (M := M) l (γ := C₁ * (M : ℝ)⁻¹) (η := (X ^ 7)⁻¹)
    (σ := fun i => ((-Q.coeff (i + 1) : ℤ) * t) • B.M.ρ (z * T.θ ω ^ (i + 1)) *ᵥ B.x) weil.natDegree_le (by omega) ?_ ?_
    (fun i l => ⟨?_, silent (l.trans_le weil.natDegree_le) ?_⟩) ?_ ?_).trans ?_
  · have r : (B.r + 1 : ℝ) ≤ X := ((le_mul_of_one_le_right (by positivity) (one_le_exp (by positivity))).trans big).trans' (mod_cast Nat.lt_two_pow_self)
    calc _ ≤ X * X / X ^ 9 := by
          gcongr ?_ * ?_ / ?_
          exact ((pow_le_pow_right₀ one (by simp)).trans small).trans (pow_le_pow_right₀ (one_le_two.trans two_le_base) n.le_succ)
      _ = _ := by field_simp
  · grw [← p₁, one_mul, MX, ← le_self_pow₀ one (by simp)]
  · have : |t * μ| ≤ (C + 1) * ℓ ^ n / M := by
      have k := (abs_sub_abs_le_abs_sub ..).trans (close.trans (div_le_self (by positivity) (by linarith)))
      grw [abs_mul, abs_mul a, la, Nat.abs_cast, abs_of_pos (pow_pos pℓ n)] at k
      rw [le_div_iff₀ (by positivity)]; linarith
    grw [norm_term_le B weil ω.1.2.pos (T.pos_θ ω) l bound, this, ← p₃]; exact le_of_eq (by ring)
  · rw [Int.cast_neg, abs_neg]; exact (coeff _).trans (le_mul_of_one_le_left (by positivity) one)
  · calc _ = ‖(M * (t * μ) - a * ℓ ^ n) • B.M.ρ (Z.phase z) *ᵥ B.x + (ℓ : ℝ) ^ n • (a • B.M.ρ (Z.phase z) *ᵥ B.x - Pi.single l 1)‖ := by
          rw [sum, B.M.ρ_eq_smul z, smul_mulVec, smul_sub, ← Pi.single_smul, smul_eq_mul, mul_one, hμ]; congr 1; push_cast; module
      _ ≤ _ := by
          grw [_root_.norm_add_le, _root_.norm_smul, _root_.norm_smul, bound, near z mem, norm_of_nonneg (pow_pos pℓ n).le, norm_eq_abs, close, ← p₂]
          exact le_of_eq (by ring)
  · rw [sum]; simpa only [pow_zero, mul_one] using silent (Nat.zero_le _) (c := M * Q.coeff 0) (by push_cast; grw [abs_mul, coeff, Nat.abs_cast, MX])
  have : M * (ℓ ^ N * (X ^ 7)⁻¹) ^ (3⁻¹ : ℝ) ≤ (M : ℝ)⁻¹ ^ (3⁻¹ : ℝ) :=
    calc _ = (M ^ 3 * (ℓ ^ N * (X ^ 7)⁻¹)) ^ (3⁻¹ : ℝ) := by
          rw [mul_rpow (x := M ^ 3) (by positivity) (by positivity)]; congr 1; exact (pow_rpow_inv_natCast M.cast_nonneg three_ne_zero).symm
      _ ≤ _ := by gcongr; grw [NX, MX]; field_simp; exact one_le_pow₀ one
  have ps := spread_nonneg T (Y := B.Y price N 0 (n + 1)) (h := h) B.r z ω
  grw [mul_add (M : ℝ), this, mul_rpow (by positivity) (by positivity)]
  linarith [show 0 ≤ C₀ * C₁ ^ (3⁻¹ : ℝ) * M * spread T (B.Y price N 0 (n + 1)) B.r h z ω by positivity]

end FiniteCoverTheory.FrobeniusIntegralMatrices.Ladder
