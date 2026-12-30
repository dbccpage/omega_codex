import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Anticanonical.Frobenius

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Anticanonical
open Matrix

variable {p : ℕ} [hp : Fact p.Prime] {n : Type} [Fintype n] {K : Type*} [NormedField K] {k : ℕ} {c M N : ℝ}

theorem norm_add_le_of_both {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y : E} (hx : ‖x‖ ≤ c)
    (hy : ‖y‖ ≤ c) : ‖x + y‖ ≤ c := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

section stage
variable {T T' F F' : (n → ℚ_[p]) → (n → ℚ_[p]) → K}

variable (T T' k c M) in
def TangentBound : Prop := ∃ μ : K, ∀ a b, ‖a‖ ≤ c → ‖b‖ ≤ (p ^ 2) ^ k * c → ‖T' a b - μ * T a b‖ ≤ M

theorem TangentBound.mono {M' : ℝ} (h : TangentBound k c M T T') (hM : M ≤ M') : TangentBound k c M' T T' :=
  h.imp fun _ h a b ha hb => (h a b ha hb).trans hM

theorem TangentBound.nonneg (h : TangentBound k c M T T') (hc : 0 ≤ c) : 0 ≤ M :=
  (norm_nonneg _).trans (h.choose_spec 0 0 (by simpa) (by rw [norm_zero]; positivity))

variable (T T') in
def powDeriv (a b : n → ℚ_[p]) : K := p ^ 2 * T a b ^ (p ^ 2 - 1) * T' a b

theorem TangentBound.pow (h : TangentBound k c M T T') (hN : ∀ a b, ‖T a b‖ ≤ N) :
    TangentBound k c (‖(p : K)‖ ^ 2 * N ^ (p ^ 2 - 1) * M) (T ^ p ^ 2) (powDeriv T T') := by
  obtain ⟨μ, h⟩ := h
  refine ⟨p ^ 2 * μ, fun a b ha hb => ?_⟩
  have eq : powDeriv T T' a b - p ^ 2 * μ * T a b ^ p ^ 2 = p ^ 2 * T a b ^ (p ^ 2 - 1) * (T' a b - μ * T a b) := by
    rw [powDeriv, ← pow_sub_one_mul (pow_ne_zero 2 hp.out.ne_zero) (T a b)]
    ring
  rw [Pi.pow_apply, Pi.pow_apply, eq]
  exact norm_mul_le_of_le (by grw [norm_mul, norm_pow, norm_pow, hN]) (h a b ha hb)

variable [DecidableEq n] [IsUltrametricDist K]

theorem TangentBound.maxNorm_coset_le (h : TangentBound (k + 1) c M F F') (hT : IsPeriodic T) (hT' : IsPeriodic T')
    (hF : IsPeriodic F) (hF' : IsPeriodic F') (hS : schroeterDefect T F = 0)
    (hS' : schroeterDefect T' F + schroeterDefect T F' = 0) (hN : ∀ a b, ‖T a b‖ ≤ N) (hc : p ^ 2 ≤ c)
    {a₀ b₀ a b : n → ℚ_[p]} (ha₀ : ‖a₀‖ ≤ c) (hb₀ : ‖b₀‖ ≤ (p ^ 2) ^ k * c) (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ (p ^ 2) ^ k * c)
    {E w : AddMonoidAlgebra K (n → ZMod (p ^ 2))} (hE : coset T' a₀ b₀ = coset T a₀ b₀ * E)
    (hw : coset F a₀ (divide 1 b₀) * w = 1) {W : ℝ} (hW : maxNorm w ≤ W) :
    maxNorm (coset T' a b - coset T a b * E) ≤ W * (M * N) := by
  obtain ⟨μ, h⟩ := h
  have value := coset_mul_eq hT hF hS a (divide 1 b) a₀ (divide 1 b₀)
  simp only [smul_divide, divide_zero] at value
  have deriv : coset F a (divide 1 b) * coset T' a₀ b₀ - coset T' a b * coset F a₀ (divide 1 b₀) +
      (coset F' a (divide 1 b) * coset T a₀ b₀ - coset T a b * coset F' a₀ (divide 1 b₀)) = 0 := by
    ext l
    simpa [schroeterDefect_eq_coeff, hT, hT', hF, hF'] using congr($hS' a (divide 1 b) (a₀ + torsion l) (divide 1 b₀))
  let Δ (a b) := coset F' a (divide 1 b) - μ • coset F a (divide 1 b)
  have hΔ {a b} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ (p ^ 2) ^ k * c) (a' b') : maxNorm (Δ a b * coset T a' b') ≤ M * N :=
    seminorm_mul_le (maxNorm_le_iff.2 fun j => h _ _ (norm_add_le_of_both ha ((norm_torsion_le j).trans hc))
      (by grw [norm_divide, hb]; exact le_of_eq (by ring))) (maxNorm_le_iff.2 fun j => hN _ _)
  have eq : coset F a₀ (divide 1 b₀) * (coset T' a b - coset T a b * E) =
      Δ a b * coset T a₀ b₀ - Δ a₀ b₀ * coset T a b := by
    simp only [Δ, Algebra.smul_def]
    rw [hE] at deriv
    linear_combination (E + algebraMap K _ μ) * value - deriv
  rw [← one_mul (_ - _), ← hw, mul_comm _ w, mul_assoc, eq]
  exact seminorm_mul_le hW (seminorm_sub_le isNonarchimedean_maxNorm (hΔ ha hb _ _) (hΔ ha₀ hb₀ _ _))

end stage

variable [DecidableEq n] [IsUltrametricDist K] {ψ : AddChar ℚ_[p] K} {T T' : ℕ → (n → ℚ_[p]) → (n → ℚ_[p]) → K}

variable (ψ T T') in
structure IsTangent : Prop where
  norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹
  char_eq_one : ∀ t, ψ t = 1 ↔ ‖t‖ ≤ 1
  norm_char : ∀ t, ‖ψ t‖ = 1
  value : IsTower ψ T
  deriv : IsTower ψ T'
  schroeter : ∀ k, schroeterDefect (T k) (T (k + 1) ^ p ^ 2) = 0
  schroeter_deriv : ∀ k,
    schroeterDefect (T' k) (T (k + 1) ^ p ^ 2) + schroeterDefect (T k) (powDeriv (T (k + 1)) (T' (k + 1))) = 0

variable (h : IsTangent ψ T T')
include h

theorem IsTangent.up (hc : 1 ≤ c) (H : TangentBound k (p * c) M (T k) (T' k)) :
    TangentBound (k + 1) c M (T (k + 1)) (T' (k + 1)) := by
  have hp0 := hp.out.pos
  refine H.imp fun μ hμ a b ha hb => ?_
  rw [h.value.succ, h.deriv.succ, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_le (H.nonneg (by positivity)) fun j => hμ _ _ ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [norm_div, Padic.norm_p, div_inv_eq_mul, mul_comm]
    gcongr
    exact norm_add_le_of_both ((IsUltrametricDist.norm_natCast_le_one _ _).trans hc) ((norm_le_pi_norm a i).trans ha)
  · grw [norm_smul, Padic.norm_p, hb, pow_succ _ k]
    exact le_of_eq (by field_simp)

theorem IsTangent.norm_coeff_le {a b : n → ℚ_[p]} {E u : AddMonoidAlgebra K (n → ZMod (p ^ 2))}
    (hE : coset (T' k) a b = coset (T k) a b * E) (hu : coset (T k) a b * u = 1) {U : ℝ} (hU : maxNorm u ≤ U)
    (H : ∀ m, ‖m‖ ≤ 1 → maxNorm (coset (T' k) a (b + m) - coset (T k) a (b + m) * E) ≤ M)
    {j : n → ZMod (p ^ 2)} (hj : j ≠ 0) : ‖E.coeff j‖ ≤ p * (U * M) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hj
  have hm : ‖(Pi.single i 1 : n → ℚ_[p])‖ ≤ 1 := by simp [Pi.norm_single]
  let χ : AddChar (n → ZMod (p ^ 2)) K :=
    { toFun j := ψ (torsion j i)
      map_zero_eq_one' := by simp
      map_add_eq_mul' j l := by
        rw [← mul_one (ψ _), ← (h.char_eq_one _).2 ((norm_le_pi_norm _ i).trans (norm_torsion_sub_le (j + l) l)),
          ← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul, add_sub_cancel_right, Pi.sub_apply, Pi.sub_apply]
        congr 1
        ring }
  have shift {S} (hS : IsTower ψ S) : coset (S k) a (b + Pi.single i 1) = ψ (a i) • twist χ (coset (S k) a b) := by
    ext j
    simp [hS.add_right _ _ _ _ hm, χ, ψ.map_add_eq_mul, mul_assoc]
  have H := H _ hm
  rw [shift h.value, shift h.deriv, smul_mul_assoc, ← smul_sub, maxNorm_smul, h.norm_char, one_mul, hE, map_mul,
    ← mul_sub] at H
  have H := seminorm_mul_le ((maxNorm_twist_le χ u).trans hU) H
  rw [← mul_assoc, ← map_mul, mul_comm u, hu, map_one, one_mul] at H
  have root : ‖(p : K)‖ ≤ ‖χ j - 1‖ := norm_le_norm_sub_one (k := 2) hp.out.ne_zero
    (by rw [← χ.map_nsmul_eq_pow, sq_nsmul_eq_zero, χ.map_zero_eq_one])
    fun h1 => hi ((norm_torsion_apply_le_one_iff j i).1 ((h.char_eq_one _).1 h1))
  grw [← inv_mul_le_iff₀ (Nat.cast_pos.2 hp.out.pos), ← h.norm_p, root, ← norm_mul, sub_one_mul]
  exact maxNorm_le_iff.1 H j

omit h in
variable (T k c) in
def HasUnitCoset (κ : ℝ) : Prop :=
  ∃ N > 0, (∀ a b, ‖T k a b‖ ≤ N) ∧ ∃ a b, ‖a‖ ≤ c ∧ ‖b‖ ≤ (p ^ 2) ^ k * c ∧
    (∃ u, coset (T k) a b * u = 1 ∧ maxNorm u ≤ κ / N) ∧
    ∃ w, coset (T (k + 1) ^ p ^ 2) a (divide 1 b) * w = 1 ∧ maxNorm w ≤ κ / N ^ p ^ 2

theorem IsTangent.down {c₀ κ : ℝ} (hU : HasUnitCoset k c₀ T κ) (hκ : 1 ≤ κ) (hc₀ : p ^ 2 ≤ c₀) (hc : c₀ ≤ c)
    (H : TangentBound (k + 1) c M (T (k + 1)) (T' (k + 1)))
    (H₀ : TangentBound (k + 1) c₀ (M / p) (T (k + 1)) (T' (k + 1))) :
    TangentBound k c (κ ^ 2 * M / p ^ 2) (T k) (T' k) := by
  obtain ⟨N, hN0, hN, a₀, b₀, ha₀, hb₀, ⟨u, hu, hU⟩, w, hw, hW⟩ := hU
  have hp0 := hp.out.pos
  have hq : (1 : ℝ) ≤ p ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 hp0)
  have hM := H.nonneg (by linarith)
  obtain ⟨E, hE⟩ : coset (T k) a₀ b₀ ∣ coset (T' k) a₀ b₀ := (IsUnit.of_mul_eq_one _ hu).dvd
  have key {c M} (hc : c₀ ≤ c) (H : TangentBound (k + 1) c M (T (k + 1)) (T' (k + 1))) {a b} (ha : ‖a‖ ≤ c)
      (hb : ‖b‖ ≤ (p ^ 2) ^ k * c) : maxNorm (coset (T' k) a b - coset (T k) a b * E) ≤ κ * M / p ^ 2 := by
    refine ((H.pow (h.value.norm_le hN k.le_succ)).maxNorm_coset_le (h.value.periodic k) (h.deriv.periodic k)
      ((h.value.periodic _).pow _)
      (fun a b m hm => by simp only [powDeriv, h.value.periodic _ a b m hm, h.deriv.periodic _ a b m hm])
      (h.schroeter k) (h.schroeter_deriv k) hN (hc₀.trans hc) (ha₀.trans hc) (by grw [hb₀, hc]) ha hb hE hw hW).trans_eq ?_
    rw [h.norm_p, ← pow_sub_one_mul (pow_ne_zero 2 hp0.ne') N]
    field_simp
  have scalar : maxNorm (E - .single 0 (E.coeff 0)) ≤ p * (κ / N * (κ * (M / p) / p ^ 2)) := by
    refine maxNorm_le_iff.2 fun j => ?_
    obtain rfl | hj := eq_or_ne j 0
    · simpa using by positivity
    · simpa [hj] using h.norm_coeff_le hE hu hU (fun m hm => key le_rfl H₀ ha₀
        (norm_add_le_of_both hb₀ (hm.trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq) (hq.trans hc₀))))) hj
  refine ⟨E.coeff 0, fun a b ha hb => ?_⟩
  have sum := seminorm_add_le (N := κ ^ 2 * M / p ^ 2) isNonarchimedean_maxNorm
    ((key hc H ha hb).trans (by gcongr; exact le_self_pow₀ hκ two_ne_zero))
    ((seminorm_mul_le (x := coset (T k) a b) (maxNorm_le_iff.2 fun _ => hN _ _) scalar).trans_eq (by field_simp))
  rw [mul_sub, sub_add_sub_cancel] at sum
  simpa [mul_comm (E.coeff 0)] using maxNorm_le_iff.1 sum 0

theorem IsTangent.iterate {κ : ℕ → ℝ} (hU : ∀ k, HasUnitCoset k c T (κ k)) (hκ1 : ∀ k, 1 ≤ κ k)
    (hκ : ∀ k, κ (k + 1) ^ 2 = κ k) (hc : p ^ 2 ≤ c) (H : TangentBound 0 (p ^ k * (p * c)) M (T 0) (T' 0)) :
    TangentBound 0 (p * c) (κ 0 ^ 6 * M / (p ^ 2) ^ k) (T 0) (T' 0) := by
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 hp.out.pos
  have hc1 : 1 ≤ c := (one_le_pow₀ hp1).trans hc
  have step {k M} (H : TangentBound (k + 1) (p * c) M (T (k + 1)) (T' (k + 1))) :
      TangentBound k (p * c) (κ k ^ 2 * (κ k * M) / p ^ 2) (T k) (T' k) := by
    have hM := H.nonneg (by positivity)
    refine h.down (hU k) (hκ1 k) hc (by nlinarith) (H.mono (le_mul_of_one_le_left hM (hκ1 k))) ?_
    refine (h.down (hU _) (hκ1 _) hc le_rfl ((h.up hc1 H).mono (le_mul_of_one_le_left hM hp1))
      ((h.up hc1 H).mono (le_of_eq (by field_simp)))).mono (le_of_eq ?_)
    rw [hκ]
    field_simp
  have up (k) {c} (hc : 1 ≤ c) (H : TangentBound 0 (p ^ k * c) M (T 0) (T' 0)) : TangentBound k c M (T k) (T' k) := by
    induction k generalizing c with
    | zero => simpa using H
    | succ k ih => exact h.up hc (ih (by nlinarith) (by rwa [← mul_assoc, ← pow_succ]))
  have down (k) {M} (H : TangentBound k (p * c) (κ k ^ 6 * M) (T k) (T' k)) :
      TangentBound 0 (p * c) (κ 0 ^ 6 * M / (p ^ 2) ^ k) (T 0) (T' 0) := by
    induction k generalizing M with
    | zero => simpa using H
    | succ k ih =>
      exact (ih (M := M / p ^ 2) ((step H).mono (le_of_eq (by rw [← hκ k]; ring)))).mono (le_of_eq (by ring))
  exact down k ((up k (by nlinarith) H).mono (le_mul_of_one_le_left (H.nonneg (by positivity)) (one_le_pow₀ (hκ1 k))))

omit h

def radius (p k : ℕ) : ℝ := Real.exp (1 / (2 ^ (k + 2) * p ^ 4))

theorem one_lt_radius (k : ℕ) : 1 < radius p k := Real.one_lt_exp_iff.2 (by have := hp.out.pos; positivity)

omit hp in
theorem radius_succ_sq (k : ℕ) : radius p (k + 1) ^ 2 = radius p k := by
  rw [radius, radius, ← Real.exp_nat_mul]
  congr 1
  ring

theorem radius_pow_lt (k : ℕ) : ((radius p k ^ 2) ^ p ^ 2) ^ p ^ 2 < p := by
  have := hp.out.pos
  refine lt_of_lt_of_le ?_ (Nat.ofNat_le_cast.2 hp.out.two_le)
  simp only [radius, ← Real.exp_nat_mul, ← Real.lt_log_iff_exp_lt two_pos]
  calc _ = (1 / 2 : ℝ) / 2 ^ k := by push_cast; field_simp; ring
    _ ≤ 1 / 2 := div_le_self (by norm_num) (one_le_pow₀ one_le_two)
    _ < _ := by linarith [Real.log_two_gt_d9]

include h in
theorem IsTangent.expansion (hN0 : 0 < N) (hN : ∀ a b, ‖T 0 a b‖ ≤ N) {a₀ b₀ : n → ℚ_[p]}
    (start : (radius p 3)⁻¹ ≤ (‖T 3 ((p : ℚ_[p]) ^ 2 • a₀) (divide 2 b₀)‖ / N) ^ p ^ 2) (hc : p ^ 2 ≤ c)
    (ha₀ : ‖a₀‖ ≤ c) (hb₀ : ‖b₀‖ ≤ c) (H : TangentBound 0 (p ^ k * (p * c)) M (T 0) (T' 0)) :
    TangentBound 0 (p * c) (p ^ 6 * M / (p ^ 2) ^ k) (T 0) (T' 0) := by
  have hq := pow_ne_zero 2 hp.out.ne_zero
  have h1 (k) := (one_lt_radius (p := p) k).le
  have h0 (k) := zero_lt_one.trans_le (h1 k)
  have small (k) : ‖(p : K)‖ * ((radius p k ^ 2) ^ p ^ 2) ^ p ^ 2 < 1 := by
    rw [h.norm_p, inv_mul_lt_one₀ (Nat.cast_pos.2 hp.out.pos)]
    exact radius_pow_lt k
  have comp (k l) : divide k (divide l b₀) = divide (k + l) b₀ := by simp only [divide, smul_smul, pow_add]
  have near := h.value.norm_le_mul (h.schroeter 0) hN h1 radius_succ_sq
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (by rw [← pow_mul, ← pow_mul]; exact le_self_pow₀ (h1 0) (by positivity)) (norm_nonneg _)) (small 0))
    hN0 (a₀ := (p : ℚ_[p]) ^ 2 • a₀) (b₀ := divide 1 b₀) (by rwa [comp])
  simp only [comp] at near
  have hM := H.nonneg (by have := (norm_nonneg _).trans ha₀; positivity)
  refine (h.iterate (κ := fun k => ((radius p k ^ 2) ^ p ^ 2) ^ p ^ 2) (fun k => ?_)
    (fun k => one_le_pow₀ (one_le_pow₀ (one_le_pow₀ (h1 k)))) (fun k => by rw [← radius_succ_sq k]; ring) hc H).mono
    (by gcongr; exact (radius_pow_lt 0).le)
  obtain ⟨hs, bd⟩ := near k
  have hk := h0 k
  have aug (k) := h.value.sum_torsion k a₀ (divide (k + 1) b₀)
  simp only [smul_divide] at aug
  refine ⟨_, mul_pos hk hs, bd, a₀, divide k b₀, ha₀, by grw [norm_divide, hb₀], ?_, ?_⟩
  · refine exists_inverse hp.out sq_nsmul_eq_zero (fun _ => bd _ _) (mul_pos hk hs) (small k) ?_
    rw [aug, mul_pow, ← pow_mul _ 2]
    gcongr
    exact le_self_pow₀ (h1 k) (by positivity)
  · refine exists_inverse_pow hp.out sq_nsmul_eq_zero (fun _ => h.value.norm_le bd k.le_succ _ _) (mul_pos hk hs)
      (one_le_pow₀ (h1 k)) (small k) ?_
    rw [comp, add_comm 1, aug, sq (radius p k), mul_assoc]
    gcongr
    refine (h.value.norm_le (near (k + 1)).2 (Nat.le_succ _) _ _).trans ?_
    gcongr
    exact radius_succ_sq (p := p) k ▸ le_self_pow₀ (h1 _) two_ne_zero

end MainClauses.AnabelianReciprocity.Forms.Siegel.Anticanonical
