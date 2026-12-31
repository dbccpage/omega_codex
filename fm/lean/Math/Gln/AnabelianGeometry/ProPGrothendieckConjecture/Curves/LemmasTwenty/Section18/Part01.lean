import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.R
open IntermediateField Polynomial ProPGrothendieck.AbsoluteGenusZero IsUltrametricDist ProPGrothendieck.CurveTowers.R
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (Qb p)} {E b n d i M A κ : ℕ} {ϖ β ω t w : Qb p} {Ψ a P : (Qb p)[X]} {R : Set (Qb p)} {γ l ε : ℝ}
theorem mk_negativePowerCoeff_mul_pow_eq_one (ω0 : ω ≠ 0) (κ : ℕ) : PowerSeries.mk (NegativePowerCoeff ω κ) * (PowerSeries.C ω + PowerSeries.X) ^ κ = 1 := by
  induction κ with
  | zero => ext (_ | m) <;> simp [NegativePowerCoeff, PowerSeries.coeff_one]
  | succ κ ih =>
    rw [pow_succ', ← mul_assoc, ← ih]
    congr 1
    ext (_ | m)
    · simp [NegativePowerCoeff, mul_add, pow_succ, ω0]
    · have := Ring.choose_succ_succ (-(κ + 1 : ℕ) : ℤ) m
      rw [show (-(κ + 1 : ℕ) : ℤ) + 1 = -κ by push_cast; ring] at this
      simp only [mul_add, map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk, NegativePowerCoeff, this, Int.cast_add]
      rw [show κ + 1 + (m + 1) = κ + (m + 1) + 1 by ring, show κ + 1 + m = κ + (m + 1) by ring, pow_succ, mul_assoc, inv_mul_cancel_right₀ ω0]
      ring
theorem norm_coeff_mul_pow_sub_C_le (ω1 : ‖ω‖ = 1) (m : ℕ) (h : ∀ j ≤ m, ‖P.coeff j - t * NegativePowerCoeff ω κ j‖ ≤ ε) : ‖(P * (C ω + X) ^ κ - C t).coeff m‖ ≤ ε := by
  have e : ((P * (C ω + X) ^ κ - C t : (Qb p)[X]) : PowerSeries (Qb p)) = (P - PowerSeries.C t * PowerSeries.mk (NegativePowerCoeff ω κ)) * ((X + C ω) ^ κ : (Qb p)[X]) := by
    push_cast
    rw [add_comm PowerSeries.X, sub_mul, mul_assoc, mk_negativePowerCoeff_mul_pow_eq_one (fun d => by simp [d] at ω1), mul_one]
  rw [← Polynomial.coeff_coe, e, PowerSeries.coeff_mul]
  refine norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (h 0 m.zero_le)) fun j o => r2_mul ?_ ?_
  · simpa using h j.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 o; omega)
  · rw [Polynomial.coeff_coe, coeff_X_add_C_pow]
    exact r2_mul (by simp [ω1]) (norm_natCast_le_one _ _)
theorem valuation_ge_eval_of_coeff (w1 : HasValuationEq w l) (l0 : 0 ≤ l) (g : γ + l ≤ 1) (h : ∀ m : ℕ, ‖P.coeff m‖ ≤ 1 ∧ ((m + 1) * l ≤ 1 → ValuationAtLeast₂ (P.coeff m) γ)) : ValuationAtLeast₂ (P.eval w) γ := by
  rw [eval_eq_sum_range]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun m _ => ?_
  have e : ‖w ^ m‖ = (p : ℝ) ^ (-(m * l)) := by rw [norm_pow, w1, prime_rpow_neg_pow]
  by_cases o : (m + 1) * l ≤ 1
  · exact r2_mul ((h m).2 o) (by rw [e]; simpa using (prime_rpow_neg_le_rpow_neg_iff (p := p)).2 (show 0 ≤ m * l by positivity))
  · rw [mul_comm]
    exact r2_mul (e ▸ prime_rpow_neg_le_rpow_neg_iff.2 (by linarith)) (h m).1
theorem coeff_mul_pow_sub_C_norm_le_and_valuation_ge (ω1 : ‖ω‖ = 1) (t1 : ‖t‖ ≤ 1) (l0 : 0 ≤ l) {k : ℝ} (h : ∀ m : ℕ, ‖P.coeff m‖ ≤ 1 ∧ ((m + k) * l ≤ 1 → ValuationAtLeast₂ (P.coeff m - t * NegativePowerCoeff ω κ m) γ)) (m : ℕ) :
    ‖(P * (C ω + X) ^ κ - C t).coeff m‖ ≤ 1 ∧ ((m + k) * l ≤ 1 → ValuationAtLeast₂ ((P * (C ω + X) ^ κ - C t).coeff m) γ) :=
  ⟨norm_coeff_mul_pow_sub_C_le ω1 m fun j _ => r2_sub (h j).1 (r2_mul t1 (r2_mul (norm_intCast_le_one _ _) (by simp [ω1]))),
    fun o => norm_coeff_mul_pow_sub_C_le ω1 m fun j u => (h j).2 (le_trans (by gcongr) o)⟩
theorem norm_teichmuller_eq_one (h : PadicElementCondition t) (o : t ≠ 0) : ‖t‖ = 1 := by
  refine (c2_t1 h).antisymm ?_
  obtain ⟨k, a, e⟩ := h
  have := c2_t1 (t := t⁻¹) ⟨k, a, by rw [inv_pow, e]⟩
  rwa [norm_inv, inv_le_one₀ (norm_pos_iff.2 o)] at this
omit hp in
theorem c2t_alg {F : Type} [Field F] {D δ η k₁ k g π e X V : F} {h κ : ℕ} (η0 : η ≠ 0) (e1 : D = δ ^ (2 * h + 1) * η * k₁) (e2 : π = η ^ 2 * g ^ (2 * h + 1) * k) (e3 : e * X * η ^ (κ + 1) = D * V) :
    X * (e * π ^ ((h + 1) * κ)) = (δ * η ^ κ * g ^ ((h + 1) * κ)) ^ (2 * h + 1) * (k₁ * V * k ^ ((h + 1) * κ)) := by
  rw [← mul_assoc, mul_comm X, eq_div_of_mul_eq (pow_ne_zero _ η0) e3, e1, e2]
  field_simp
  ring
theorem c2t_mod (ba : Ba K E ϖ) (mo : IsModelPolynomialWithSmallRoots K E b n d β X Ψ R) (mq : HasInverseSquareLead K ϖ β ω Ψ A i (n / E / p ^ b) γ) (bd : ModelParameterBounds p E b d i (8 * p ^ i) M (n / E) γ) (te : PadicElementCondition t) (ap : DerivativeHasNegativePowerLead K ϖ ω t a M (κ + 1) (n / E / p ^ b) γ)
    (h : ‖(p : Qb p)‖ ≤ (p : ℝ) ^ (-γ) ∧ (p : ℝ) ^ (-γ) < 1) {F₁ : IntermediateField K (Qb p)} (F₂ : IntermediateField K (Qb p)) (c : ℕ) {w' D ζ : Qb p} (hw : w ∈ R) (hw' : w' ∈ R) (vw : HasValuationEq w (n / E / p ^ b)) (w1 : w ∈ F₁)
    {τ : Qb p ≃ₐ[K] Qb p} (hτ : ∀ x ∈ F₁, τ x = x) (hζ : IsPrimitiveRoot ζ d) (eD : D ^ (p ^ b - 1) = -β * (derivative Ψ).eval w) {B : (Qb p)[X]}
    (hA : ∀ i, B.coeff i ∈ F₁ ∧ ‖B.coeff i‖ ≤ 1) (eA : ValuationAtLeast₂ (w' - w - D - D ^ 2 * B.eval D) (1 / 4)) :
    HasValuationEq D (n / E / (p ^ b - 1)) ∧ ‖ω + w‖ = 1 ∧ ‖(derivative Ψ).eval w‖ = 1 ∧ ω + w ∈ F₁ ∧ (derivative Ψ).eval w ∈ F₁ ∧ (derivative a).eval w ∈ F₁ ∧
    (∃ k ∈ approximatePowersSubring F₂ c h, ‖k‖ = 1 ∧ D = (D / w) ^ p ^ b * (ω + w) * k) ∧ (∃ k ∈ approximatePowersSubring F₂ c h, ‖k‖ = 1 ∧ (ω + w) ^ 2 * w ^ p ^ b = β * k) ∧ ϖ ^ M * (derivative a).eval w * (ω + w) ^ (κ + 1) ∈ approximatePowersSubring F₂ c h ∧
    ‖ϖ ^ M * (derivative a).eval w * D - t * ((w' - w) / ω ^ (κ + 1))‖ < ‖D‖ ∧ ‖ϖ ^ M * (a.eval w' - a.eval w)‖ ≤ 1 ∧
    (τ D = ζ * D → ∀ j k, k ≤ i → j * p ^ k ≡ 1 [MOD d] → ‖c2P τ ζ d j (a.eval w' - a.eval w - (derivative a).eval w * D)‖ ≤ 1) := by
  obtain ⟨μ0, μ1, q2, -, pd⟩ := c2_num ba mo
  obtain ⟨b0, co, -, -, -, Ψ1, -, vβ, -, -, -, -, rfl⟩ := mo
  obtain ⟨ib, cd, n1, n4, -⟩ := bd
  obtain ⟨tω, ω0, ⟨s, s0, ts, hs⟩, -⟩ := mq
  have ne : ‖ϖ ^ M‖ = (p : ℝ) ^ (-((M : ℝ) / E)) := by simpa using c2_e (c := 0) (M := M) ba
  have γ0 := c2_r1.1 h.2
  have eK : ϖ ^ M ∈ K := pow_mem ba.2.2.2.1 _
  have N0 : 0 ≤ (M : ℝ) / E := by positivity
  have e1 : ‖ϖ ^ M‖ ≤ 1 := by rw [ne]; simpa using (prime_rpow_neg_le_rpow_neg_iff (p := p)).2 N0
  have hK := ba.2.2.1
  have ω1 := norm_teichmuller_eq_one tω ω0
  have s1 := norm_teichmuller_eq_one ts s0
  unfold DerivativeHasNegativePowerLead at ap
  generalize ϖ ^ M = e at *
  generalize (M : ℝ) / E = N at *
  generalize (n / E : ℝ) = μ at *
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have l0 : 0 ≤ μ / p ^ b := by positivity
  have l1 : μ / p ^ b ≤ μ := div_le_self μ0.le (by linarith)
  have e0 : e ≠ 0 := norm_pos_iff.1 (ne ▸ Real.rpow_pos_of_pos p0 _)
  have w0 : w ≠ 0 := norm_pos_iff.1 (vw ▸ Real.rpow_pos_of_pos p0 _)
  have z1 : ∀ {x : Qb p}, ‖x‖ = 1 → x ≠ 0 := fun h d => by simp [d] at h
  have iK : ∀ x ∈ K, x ∈ F₁.toSubring := fun x hx => F₁.algebraMap_mem ⟨x, hx⟩
  have uη : ‖ω + w‖ = 1 := ω1 ▸ c2_eq (by simpa [ω1] using hw.2)
  have uΨ : ‖(derivative Ψ).eval w‖ = 1 := Ψ1 ▸ c2_eq (Ψ1 ▸ c2_d1 (fun i => (co i).2.2.2) hw.2)
  have q1 : 1 < p ^ b := Nat.one_lt_pow b0 hp.out.one_lt
  have vD : ‖D‖ = (p : ℝ) ^ (-(μ / (p ^ b - 1))) := by
    have := congrArg norm eD
    rw [norm_mul, norm_pow, uΨ, norm_neg, vβ, mul_one] at this
    rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) (show p ^ b - 1 ≠ 0 by omega), this, prime_rpow_neg_pow, Nat.cast_sub q1.le]
    push_cast
    rw [mul_div_cancel₀ _ (by linarith)]
  have D1 : ‖D‖ < 1 := vD ▸ c2_r1.2 (div_pos μ0 (by linarith))
  have D0 : 0 < ‖D‖ := vD ▸ Real.rpow_pos_of_pos p0 _
  have aW : ∀ m, ‖(C e * a).coeff m‖ ≤ 1 := fun m => by rw [coeff_C_mul]; exact (ap m).2.1
  have x0 := coeff_mul_pow_sub_C_norm_le_and_valuation_ge (k := 0) ω1 s1.le l0 fun m => ⟨(co m).2.2.2, fun o => hs m (by simpa using o)⟩
  have x1 := valuation_ge_eval_of_coeff vw l0 (by linarith) fun m => ⟨(x0 m).1, fun o => (x0 m).2 (by linarith)⟩
  have x2 := valuation_ge_eval_of_coeff (P := derivative (Ψ * (C ω + X) ^ 2 - C s)) vw l0 (by linarith : γ + _ ≤ 1) fun m => by
    have : ‖((m : Qb p) + 1)‖ ≤ 1 := by exact_mod_cast norm_natCast_le_one (Qb p) (m + 1)
    rw [coeff_derivative]
    exact ⟨r2_mul (x0 _).1 this, fun o => r2_mul ((x0 _).2 (by simpa using o)) this⟩
  have x3 := valuation_ge_eval_of_coeff vw l0 (by linarith : γ + _ ≤ 1) (coeff_mul_pow_sub_C_norm_le_and_valuation_ge (P := derivative (C e * a)) ω1 (c2_t1 te) l0 fun m =>
    ⟨r2_O.1 (coeff_derivative_mem_subring₂ (T := (algebraicIntegerValuationSubring p).toSubring) (fun i => r2_O.2 (aW i)) m), fun o => by simpa only [derivative_C_mul, coeff_C_mul] using (ap m).2.2 o⟩)
  have ew : w ^ p ^ b = -β * Ψ.eval w := by
    have := hw.1
    simp only [eval_add, eval_pow, eval_mul, eval_C, eval_X] at this
    linear_combination this
  simp only [derivative_sub, derivative_mul, derivative_pow, derivative_add, derivative_C, derivative_X, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_zero, eval_one, zero_mul, zero_add] at x1 x2 x3
  have y1 : ‖Ψ.eval w * (ω + w) ^ 2‖ = 1 := s1 ▸ c2_eq (s1 ▸ x1.trans_lt h.2)
  have y2 : ‖Ψ.eval w‖ = 1 := by simpa [uη] using y1
  have y3 : ‖(derivative Ψ).eval w * (ω + w) / Ψ.eval w‖ = 1 := by simp [uη, uΨ, y2]
  have da : e * (derivative a).eval w = (derivative (C e * a)).eval w := by simp
  refine ⟨vD, uη, uΨ, add_mem (iK _ (hK _ tω)) w1, eval_mem_subring_of_coeff_mem (coeff_derivative_mem_subring₂ fun i => iK _ (co i).2.1) w1, eval_mem_subring_of_coeff_mem (coeff_derivative_mem_subring₂ fun i => iK _ (ap i).1) w1,
    ⟨_, (inv_mem_approximatePowersSubring_of_norm_one (c2_nr (neg_mem (ofNat_mem _ 2)) ?_) y3).1, by rw [norm_inv, y3, inv_one], ?_⟩, ⟨_, neg_mem (c2_nr (c2_tw hK ts) x1), by rwa [norm_neg], by rw [ew]; ring⟩,
    c2_nr (c2_tw hK te) x3, ?_, ?_, fun hD j k kc jk => ?_⟩
  · have := z1 y2
    have := z1 uη
    refine (r2_mul x2 (b := ((ω + w) * Ψ.eval w)⁻¹) (by simp [uη, y2])).trans_eq' (congrArg _ ?_)
    push_cast
    field_simp
    ring
  · have := z1 y2
    have := z1 uη
    have := z1 uΨ
    have β0 : β ≠ 0 := norm_pos_iff.1 (vβ ▸ Real.rpow_pos_of_pos p0 _)
    rw [div_pow, ew, ← mul_pow_sub_one (by omega : p ^ b ≠ 0) D, eD]
    field_simp
  · have a0 := ((ap 0).2.2 (by simpa using l1.trans (by linarith))).trans_lt h.2
    simp only [coeff_derivative, NegativePowerCoeff, Ring.choose_zero_right, Nat.cast_zero, zero_add, mul_one, Int.cast_one, one_mul, add_zero] at a0
    have a1 := norm_add_lt_of_lt_of_lt (c2_d1 aW hw.2) a0
    rw [coeff_C_mul, sub_add_sub_cancel, ← da] at a1
    have a2 : ‖D ^ 2 * B.eval D‖ < ‖D‖ := (r2_mul le_rfl (r2_O.1 (eval_mem_subring_of_coeff_mem (T := (algebraicIntegerValuationSubring p).toSubring) (fun i => r2_O.2 (hA i).2) (r2_O.2 D1.le)))).trans_lt (by
      rw [sq, norm_mul]; exact mul_lt_of_lt_one_left D0 D1)
    have a3 := norm_add_lt_of_lt_of_lt (eA.trans_lt (vD ▸ prime_rpow_neg_lt_rpow_neg_iff.2 (by rw [div_lt_iff₀ (by linarith)]; linarith))) a2
    exact (norm_sub_lt_of_lt_of_lt₂ (a := (e * (derivative a).eval w - t * ω⁻¹ ^ (κ + 1)) * D) (by rw [norm_mul]; exact mul_lt_of_lt_one_left D0 a1)
      ((r2_mul le_rfl (r2_mul (c2_t1 te) (b := ω⁻¹ ^ (κ + 1)) (by simp [ω1]))).trans_lt a3)).trans_eq' (congrArg _ (by rw [div_eq_mul_inv, ← inv_pow]; ring))
  · have := fun x (hx : ‖x‖ < 1) => r2_O.1 (eval_mem_subring_of_coeff_mem (T := (algebraicIntegerValuationSubring p).toSubring) (fun i => r2_O.2 (aW i)) (r2_O.2 hx.le))
    simpa [mul_sub] using r2_sub (this w' hw'.2) (this w hw.2)
  · refine c2_exp hζ pd (hK _ (padicElementCondition_of_pow_eq_one pd hζ.1)) (T := F₁.toSubring ⊓ (algebraicIntegerValuationSubring p).toSubring) (fun x hx => ⟨hτ x hx.1, r2_O.1 hx.2⟩) ⟨iK _ eK, r2_O.2 e1⟩ e0
      (fun i => ⟨mul_mem (iK _ eK) (iK _ (ap i).1), r2_O.2 (ap i).2.1⟩) (fun i => ⟨(hA i).1, r2_O.2 (hA i).2⟩) ⟨w1, r2_O.2 hw.2.le⟩ hw'.2.le D1.le hD
      (eA.trans (ne ▸ prime_rpow_neg_le_rpow_neg_iff.2 (by linarith))) (fun m hm => ?_) kc jk
    rw [vD, ne, prime_rpow_neg_pow, prime_rpow_neg_le_rpow_neg_iff, ← mul_div_assoc, le_div_iff₀ (by linarith)]
    have : (d : ℝ) < m * p ^ i := by exact_mod_cast hm
    exact le_of_mul_le_mul_right (a := (p : ℝ) ^ i) (by nlinarith) (by positivity)
end
theorem c2_of : R1 → R2 → ProPGrothendieck.CurveTowers.R.LoneTermRamifies → C2 := by
  rintro r1 r2 ca p hp K E ϖ Z b n d β _ Ψ R ba zp mo A i M κ γ ω ω₁ t a Ψ₁ R₁ a₁ rfl mo₁ mq mq₁ bd nd te t0 ap ap₁ w hw w' hw' z hz z' hz' e n0 n1 ve Y hY
  have vw := ((r1 p K E ϖ Z b n d β X Ψ R ba zp mo).2.1 w hw).1
  have vz := ((r1 p K E ϖ Z b n d β X Ψ₁ R₁ ba zp mo₁).2.1 z hz).1
  obtain ⟨-, f1, df, f2, τ, τZ, τw, ζ, hω, r⟩ := r2 p K E ϖ Z b n d β X Ψ R ba zp mo w hw
  obtain ⟨D, DF, hD, eD, B, hA, eA⟩ := r w' hw' n0
  obtain ⟨tr, -, -, -, τ₁, -, -, ζ₁, -, r⟩ := r2 p K E ϖ Z b n d β X Ψ₁ R₁ ba zp mo₁ z hz
  obtain ⟨D₁, DF₁, -, eD₁, B₁, hA₁, eA₁⟩ := r z' hz' n1
  rw [derivative_X, eval_one, one_pow, mul_one] at eD eD₁
  obtain ⟨μ0, μ1, q2, pq, pd⟩ := c2_num ba mo
  obtain ⟨ib, cd, b1, -, b4⟩ := id bd
  obtain ⟨g, hg⟩ : Odd (p ^ i) := (hp.out.odd_of_ne_two ba.1).pow
  have nd' : ¬ p ^ i ∣ M + A * ((g + 1) * κ) := fun o => nd ((Nat.dvd_add_iff_left (dvd_mul_right (p ^ i) (κ * A))).2 ((o.mul_left 2).trans (dvd_of_eq (by rw [hg]; ring))))
  obtain ⟨c, M', pM, eM⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := M + A * ((g + 1) * κ)) (fun o => nd' (o ▸ dvd_zero _)) p hp.out.ne_one
  have ci : c < i := by_contra fun o => nd' (eM ▸ (pow_dvd_pow p (not_lt.1 o)).mul_right _)
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have p2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hK := ba.2.2.1
  have ωK := hK _ (padicElementCondition_of_pow_eq_one pd hω.1)
  have l0 : (0 : ℝ) < n / E / p ^ b := by positivity
  have l1 : (p : ℝ) ^ c * (n / E / p ^ b) ≤ p ^ i * (n / E / p ^ b) := by gcongr; linarith
  have l2 : n / E / p ^ b ≤ (p : ℝ) ^ c * (n / E / p ^ b) := le_mul_of_one_le_left l0.le (one_le_pow₀ (by linarith))
  have l3 : (n / E : ℝ) / (p ^ b - 1) ≤ 2 * (n / E / p ^ b) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  push_cast at b4
  rw [mul_div_assoc, mul_assoc, lt_min_iff] at b4
  obtain ⟨b2, b3⟩ := b4
  have γ0 : 0 < γ := by linarith
  have N0 : 0 < (M : ℝ) / E := by linarith
  have N1 : (M : ℝ) / E / p ≤ M / E / 2 := by gcongr
  have h : ‖(p : Qb p)‖ ≤ (p : ℝ) ^ (-γ) ∧ (p : ℝ) ^ (-γ) < 1 := ⟨norm_prime_eq_rpow_neg_one₂ (p := p) ▸ prime_rpow_neg_le_rpow_neg_iff.2 (by linarith), c2_r1.2 γ0⟩
  have sR : ∀ x ∈ R, x ∈ adjoin K R := subset_adjoin K R
  have l : K⟮w⟯ ≤ adjoin K R := adjoin_simple_le_iff.2 (sR w hw)
  have zw : z ∈ K⟮w⟯ := e ▸ mem_adjoin_simple_self K z
  have sR₁ : ∀ x ∈ R₁, x ∈ adjoin K R := fun x hx => by
    obtain ⟨σ, -, rfl⟩ := tr x hx
    exact (adjoin_simple_le_iff.2 (sR _ (c2_orb mo σ hw)) : _ ≤ (adjoin K R).comap (σ : Qb p →ₐ[K] Qb p)) zw
  replace DF₁ : D₁ ∈ adjoin K R := adjoin_le_iff.2 sR₁ DF₁
  have hτ : ∀ x ∈ K⟮w⟯, τ x = x := fun x hx => by
    induction hx using adjoin_induction with
    | mem x hx => rw [hx, τw]
    | algebraMap x => exact τ.commutes x
    | add x y _ _ a b => rw [map_add, a, b]
    | inv x _ a => rw [map_inv₀, a]
    | mul x y _ _ a b => rw [map_mul, a, b]
  obtain ⟨vD, uη, uΨ, mη, mΨ, ma, ⟨k₁, k1, k2, k3⟩, ⟨k₂, k4, k5, k6⟩, aW, a1, a2, a3⟩ := c2t_mod ba mo mq bd te ap h (adjoin K R) (c + 1) hw hw' vw (mem_adjoin_simple_self K w) hτ hω eD hA eA
  obtain ⟨vD₁, uη₁, uΨ₁, mη₁, mΨ₁, ma₁, ⟨j₁, j1, j2, j3⟩, ⟨j₂, j4, j5, j6⟩, aW₁, c1, c2, c3⟩ := c2t_mod ba mo₁ mq₁ bd te ap₁ h (adjoin K R) (c + 1) hz hz' vz zw hτ hω eD₁ (e ▸ hA₁) eA₁
  obtain ⟨⟨tω, ω0, -, β₀, h0, hβ⟩, tω₁, ω1, -⟩ := And.intro mq mq₁
  have ev : ∀ P : (Qb p)[X], (∀ m, P.coeff m ∈ K) → ∀ x ∈ adjoin K R, P.eval x ∈ adjoin K R := fun P hP x hx =>
    eval_mem_subring_of_coeff_mem (T := (adjoin K R).toSubring) (fun m => (adjoin K R).algebraMap_mem ⟨_, hP m⟩) hx
  have AF : a.eval w' - a.eval w - a₁.eval z' + a₁.eval z ∈ adjoin K R := add_mem (sub_mem (sub_mem (ev a (fun m => (ap m).1) _ (sR _ hw')) (ev a (fun m => (ap m).1) _ (sR _ hw)))
    (ev a₁ (fun m => (ap₁ m).1) _ (sR₁ _ hz'))) (ev a₁ (fun m => (ap₁ m).1) _ (sR₁ _ hz))
  have ne : ‖ϖ ^ M‖ = (p : ℝ) ^ (-((M : ℝ) / E)) := by simpa using c2_e (c := 0) (M := M) ba
  have β0 : β ≠ 0 := norm_pos_iff.1 (mo.2.2.2.2.2.2.2.1 ▸ Real.rpow_pos_of_pos p0 _)
  have D0 : D ≠ 0 := norm_pos_iff.1 (vD ▸ Real.rpow_pos_of_pos p0 _)
  have w0 : w ≠ 0 := norm_pos_iff.1 (vw ▸ Real.rpow_pos_of_pos p0 _)
  have z0 : z ≠ 0 := norm_pos_iff.1 (vz ▸ Real.rpow_pos_of_pos p0 _)
  have wz : ‖w / z‖ = 1 := by rw [norm_div, vw, ← vz, div_self (norm_ne_zero_iff.2 z0)]
  have wF := div_mem (sR w hw) (sR₁ z hz)
  have z1 : ∀ {x : Qb p}, ‖x‖ = 1 → x ≠ 0 := fun h d => by simp [d] at h
  generalize ω + w = η, (derivative Ψ).eval w = ψ, (derivative a).eval w = α, ω₁ + z = η₁, (derivative Ψ₁).eval z = ψ₁, (derivative a₁).eval z = α₁ at *
  obtain ⟨u, rfl⟩ : ∃ u, D₁ = u * D := ⟨D₁ / D, by field_simp⟩
  have uF : u ∈ adjoin K R := by simpa [D0] using div_mem DF₁ DF
  have DD : ‖u * D‖ = ‖D‖ := vD₁.trans vD.symm
  have u1 : ‖u‖ = 1 := by rwa [norm_mul, mul_eq_right₀ (norm_ne_zero_iff.2 D0)] at DD
  have eu : u ^ (p ^ b - 1) = ψ₁ / ψ := by
    rw [eq_div_iff (z1 uΨ)]
    refine mul_left_cancel₀ β0 ?_
    rw [mul_pow] at eD₁
    linear_combination u ^ (p ^ b - 1) * eD - eD₁
  have τu : τ u = u := (div_eq_one_iff_eq (z1 u1)).1 (eq_one_of_pow_eq_one_of_norm_sub_one_lt₄ pq (by
    rw [div_pow, ← map_pow, hτ _ (eu ▸ div_mem mΨ₁ mΨ), div_self (pow_ne_zero _ (z1 u1))])
    (by rw [div_sub_one (z1 u1), norm_div, u1, div_one]; exact c2_res hK τ u1.le))
  have hD₁ : τ (u * D) = ζ * (u * D) := by rw [map_mul, τu, hD]; ring
  have q0 : p ^ b ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have η0 := z1 uη
  have η1 := z1 uη₁
  have r1 : ‖η₁ / η‖ = 1 := by simp [uη, uη₁]
  have rW : η₁ / η ∈ approximatePowersSubring (adjoin K R) (c + 1) h := by
    have e2 : (w / z) ^ p ^ b * j₂ * k₂⁻¹ = (η₁ / η) ^ 2 := by
      have := z1 k5
      rw [div_pow, div_pow]
      field_simp
      linear_combination j₂ * k6 - k₂ * j6
    have := mul_mem (mul_mem (pow_prime_pow_mem_approximatePowersSubring (h := h) wF (show c + 1 ≤ b by omega) (by rw [norm_pow, wz, one_pow])) j4) (inv_mem_approximatePowersSubring_of_norm_one k4 k5).1
    rw [e2] at this
    have := mul_mem (pow_prime_pow_mem_approximatePowersSubring (h := h) (div_mem (l mη₁) (l mη)) (show c + 1 ≤ i from ci) (by rw [norm_pow, r1, one_pow])) (inv_mem_approximatePowersSubring_of_norm_one (pow_mem this g) (by rw [norm_pow, norm_pow, r1, one_pow, one_pow])).1
    rwa [hg, pow_succ', pow_mul, mul_inv_cancel_right₀ (pow_ne_zero _ (pow_ne_zero _ (z1 r1)))] at this
  have uW : u ∈ approximatePowersSubring (adjoin K R) (c + 1) h := by
    have := mul_mem (mul_mem (mul_mem (pow_prime_pow_mem_approximatePowersSubring (h := h) (mul_mem uF wF) (show c + 1 ≤ b by omega) (by rw [norm_pow, norm_mul, u1, wz, mul_one, one_pow])) rW) j1) (inv_mem_approximatePowersSubring_of_norm_one k1 k2).1
    convert this using 1
    have := z1 k2
    refine mul_right_cancel₀ D0 (j3.trans ?_)
    conv_rhs => rw [k3]
    rw [show u * D / z = u * (w / z) * (D / w) by field_simp, mul_pow _ (D / w)]
    field_simp
  have κ1 := norm_eq_one_of_norm_sub_one_lt_one₆ (hβ.trans_lt h.2)
  have vX : ‖ϖ ^ M * (α * D - α₁ * (u * D))‖ = ‖D‖ := by
    have : ‖t * ((w' - w) / ω ^ (κ + 1) - (z' - z) / ω₁ ^ (κ + 1))‖ = ‖D‖ := by rw [norm_mul, norm_teichmuller_eq_one te t0, one_mul, ve, vD]
    rw [← this]
    exact c2_eq (((norm_sub_lt_of_lt_of_lt₂ a1 (c1.trans_eq DD)).trans_eq this.symm).trans_eq' (congrArg _ (by ring)))
  have e4 : ϖ ^ M * (α * D - α₁ * (u * D)) * η ^ (κ + 1) = D * (ϖ ^ M * α * η ^ (κ + 1) - ϖ ^ M * α₁ * η₁ ^ (κ + 1) * u * (η₁ / η)⁻¹ ^ (κ + 1)) := by
    rw [inv_div, div_pow]
    field_simp
  have vV := congrArg norm e4
  rw [norm_mul, vX, norm_pow, uη, one_pow, norm_mul, mul_right_inj' (norm_ne_zero_iff.2 D0)] at vV
  have k7 : ‖k₂ * (β / (β₀ ^ p ^ i * ϖ ^ A))‖ = 1 := by rw [norm_mul, k5, κ1, mul_one]
  obtain ⟨y, yF, hy⟩ := (inv_mem_approximatePowersSubring_of_norm_one (mul_mem (mul_mem k1 (sub_mem aW (mul_mem (mul_mem aW₁ uW) (pow_mem (inv_mem_approximatePowersSubring_of_norm_one rW r1).1 (κ + 1))))) (pow_mem (inv_mem_approximatePowersSubring_of_norm_one (mul_mem k4 (c2_nr (one_mem _) hβ)) k7).1 ((g + 1) * κ)))
    (by rw [norm_mul, norm_mul, k2, ← vV, norm_pow, norm_inv, k7]; simp)).2
  have β1 : β₀ ≠ 0 := fun o => by simp [o, hp.out.ne_zero] at κ1
  have pw : ∀ x : Qb p, (x ^ p ^ (b - i)) ^ (2 * g + 1) = x ^ p ^ b := fun x => by rw [← hg, ← pow_mul, ← pow_add, Nat.sub_add_cancel ib]
  have e5 := c2t_alg (δ := (D / w) ^ p ^ (b - i)) (g := w ^ p ^ (b - i) / β₀) (h := g) (π := ϖ ^ A) (k := (k₂ * (β / (β₀ ^ p ^ i * ϖ ^ A)))⁻¹) η0 (by rwa [pw]) (by
    have := z1 k5
    rw [div_pow, pw, ← hg, ← mul_div_assoc, k6]
    field_simp) e4
  rw [← pow_mul, ← pow_add, eM, ← hg] at e5
  have G0 : (D / w) ^ p ^ (b - i) * η ^ κ * (w ^ p ^ (b - i) / β₀) ^ ((g + 1) * κ) ≠ 0 := by simp [D0, w0, η0, β1]
  have GF : (D / w) ^ p ^ (b - i) * η ^ κ * (w ^ p ^ (b - i) / β₀) ^ ((g + 1) * κ) ∈ adjoin K R := mul_mem (mul_mem (pow_mem (div_mem DF (sR w hw)) _) (pow_mem (l mη) _))
    (pow_mem (div_mem (pow_mem (sR w hw) _) ((adjoin K R).algebraMap_mem ⟨_, h0⟩)) _)
  generalize (D / w) ^ p ^ (b - i) * η ^ κ * (w ^ p ^ (b - i) / β₀) ^ ((g + 1) * κ) = G at e5 G0 GF
  have fx := c2_fix hω pd ωK l (f1 ▸ q0) (f1 ▸ f2) hτ DF D0 hD
  have e3 : ‖ϖ ^ M * (a.eval w' - a.eval w - a₁.eval z' + a₁.eval z)‖ ≤ 1 := (r2_sub a2 c2).trans_eq' (congrArg _ (by ring))
  have key : ∀ j k, k ≤ i → j * p ^ k ≡ 1 [MOD d] → ‖c2P τ ζ d j (a.eval w' - a.eval w - a₁.eval z' + a₁.eval z) - if 1 ≡ j [MOD d] then α * D - α₁ * (u * D) else 0‖ ≤ 1 := fun j k kc jk => by
    rw [← eigenprojection_apply_eigenvector hω pd ωK j 1 (by rw [map_sub, map_mul, map_mul τ α₁, hD, hD₁, hτ _ ma, hτ _ ma₁]; ring), ← map_sub]
    refine (r2_sub (a3 hD j k kc jk) (c3 hD₁ j k kc jk)).trans_eq' ?_
    rw [← map_sub]; congr 2; ring
  have s1 := key 1 0 (by omega) (by simp [Nat.ModEq])
  rw [if_pos (Nat.ModEq.refl _)] at s1
  generalize a.eval w' - a.eval w - a₁.eval z' + a₁.eval z = Δ at *
  obtain ⟨U, hU⟩ : ∃ U : Qb p, U ^ p - U = τ Δ - Δ := by
    obtain ⟨U, hU⟩ := IsAlgClosed.exists_root (X ^ p - (X + C (τ Δ - Δ))) (by
      rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_add_C, degree_X_pow]; exact_mod_cast hp.out.one_lt), degree_X_pow]; exact_mod_cast hp.out.ne_zero)
    exact ⟨U, by simp only [IsRoot, eval_sub, eval_add, eval_pow, eval_X, eval_C] at hU; linear_combination hU⟩
  have pN := Real.rpow_pos_of_pos p0 (-((M : ℝ) / E))
  obtain ⟨σ, g1, g2⟩ := ca p K E ϖ _ _ τ d c M' _ _ γ ζ Δ (G ^ p ^ (i - (c + 1)) * y) _ U (fun j => c2P τ ζ d j Δ) ba df l (f1 ▸ f2) fx hω
    (fun h => ((Nat.Prime.dvd_mul hp.out).1 h).elim pd pM) ((Nat.pow_le_pow_right hp.out.pos ci.le).trans_lt cd) AF (mul_mem (pow_mem GF _) yF)
    (fun j => mul_inv_cancel_left₀ (z1 (padicAlgCl_norm_natCast_eq_one pd)) _) γ0 b1 (by rwa [norm_mul, ne, ← le_div_iff₀' pN, one_div, ← Real.rpow_neg p0.le] at e3)
    (fun j k k0 kc jk => by
      have := key j k (kc.trans ci.le) jk
      rw [if_neg fun h => ?_] at this
      · simpa [ValuationAtLeast₂] using this
      have a := Nat.one_lt_pow (show k ≠ 0 by omega) hp.out.one_lt
      have a' := (Nat.pow_le_pow_right hp.out.pos (kc.trans ci.le)).trans_lt cd
      have := ((h.mul_right _).trans jk).eq_of_lt_of_lt (by omega) (by omega)
      omega)
    (s1.trans_eq (by simp)) (hy.trans_eq' (by rw [sub_sub_cancel, e5, mul_pow (G ^ _), ← pow_mul, ← pow_add, Nat.sub_add_cancel ci, mul_div_mul_left _ _ (pow_ne_zero _ G0)])) (by linarith) N0 (fun h => by
      have a := r2_sub h (s1.trans (by simpa using (prime_rpow_neg_le_rpow_neg_iff (p := p) (x := 0)).2 (show -((M : ℝ) / E / p + p ^ c * (n / E / p ^ b)) ≤ 0 from neg_nonpos.2 (by positivity))))
      rw [sub_sub_cancel, ← mul_le_mul_iff_right₀ pN, ← Real.rpow_add p0, ← ne, ← norm_mul, vX, vD, ← neg_add, prime_rpow_neg_le_rpow_neg_iff] at a
      linarith) hU
  obtain ⟨σ, s1, s2, s3⟩ := c2_as hK zp.1 τZ (fun a h => (fx a h).1) g1 AF hY hU (by rw [ne]; exact (c2_r1.2 N0).le) (by rw [ne, norm_prime_eq_rpow_neg_one₂, prime_rpow_neg_le_rpow_neg_iff]; linarith) e3 g2
  exact ⟨σ, s1, fun x hx => s2 x (hx.elim (sR x) (sR₁ x)), s3⟩
end ProPGrothendieck.CurveTowers.T.R
