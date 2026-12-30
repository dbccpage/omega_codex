import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.R
open IntermediateField Polynomial ProPGrothendieck.AbsoluteGenusZero IsUltrametricDist
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (Qb p)} {E b n d c i M : ℕ} {ϖ β β₀ : Qb p} {S Ψ a : (Qb p)[X]} {R : Set (Qb p)} {γ : ℝ} {t : ℕ → Qb p}

theorem prime_rpow_neg_le_rpow_neg_iff {x y : ℝ} : (p : ℝ) ^ (-x) ≤ (p : ℝ) ^ (-y) ↔ y ≤ x := by
  rw [Real.rpow_le_rpow_left_iff (by exact_mod_cast hp.out.one_lt), neg_le_neg_iff]

theorem prime_rpow_neg_lt_rpow_neg_iff {x y : ℝ} : (p : ℝ) ^ (-x) < (p : ℝ) ^ (-y) ↔ y < x := lt_iff_lt_of_le_iff_le prime_rpow_neg_le_rpow_neg_iff

theorem c2_r1 {x : ℝ} : (p : ℝ) ^ (-x) < 1 ↔ 0 < x := by simpa using prime_rpow_neg_lt_rpow_neg_iff (p := p) (x := x) (y := 0)

omit hp in
theorem prime_rpow_neg_pow (x : ℝ) (m : ℕ) : ((p : ℝ) ^ (-x)) ^ m = (p : ℝ) ^ (-(m * x)) := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p)]; congr 1; ring

theorem norm_prime_eq_rpow_neg_one₂ : ‖(p : Qb p)‖ = (p : ℝ) ^ (-(1 : ℝ)) := by
  rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', Padic.norm_p, Real.rpow_neg_one]

theorem c2_e (ba : Ba K E ϖ) : ‖ϖ ^ (p ^ c * M)‖ = (p : ℝ) ^ (-((p : ℝ) ^ c * M / E)) := by
  rw [norm_pow, ba.2.2.2.2.1, prime_rpow_neg_pow]; congr 2; push_cast; ring

theorem c2_num (ba : Ba K E ϖ) (mo : IsModelPolynomialWithSmallRoots K E b n d β S Ψ R) : 0 < (n / E : ℝ) ∧ (n / E : ℝ) < 1 / 2 ∧ (2 : ℝ) ≤ p ^ b - 1 ∧ ¬ p ∣ p ^ b - 1 ∧ ¬ p ∣ d := by
  obtain ⟨b0, -, -, -, -, -, -, -, l, nd, e, -⟩ := mo
  have E0 : (0 : ℝ) < E := by exact_mod_cast Nat.pos_of_ne_zero ba.2.1
  have p3 : 3 ≤ p ^ b := le_trans (by have := hp.out.two_le; have := ba.1; omega) (Nat.le_self_pow b0 p)
  have q : ¬ p ∣ p ^ b - 1 := fun h => hp.out.one_lt.ne' (Nat.dvd_one.1 (by simpa [Nat.sub_sub_self (show 1 ≤ p ^ b by omega)] using Nat.dvd_sub (dvd_pow_self p b0) h))
  refine ⟨div_pos (by exact_mod_cast Nat.pos_of_ne_zero fun h : n = 0 => nd (h ▸ dvd_zero _)) E0, ?_, ?_, q, fun h => q (e ▸ h.mul_right _)⟩
  · rw [div_lt_div_iff₀ E0 two_pos]; exact_mod_cast (by omega : n * 2 < 1 * E)
  · have : (3 : ℝ) ≤ p ^ b := by exact_mod_cast p3
    linarith

theorem c2_orb (mo : IsModelPolynomialWithSmallRoots K E b n d β S Ψ R) (σ : Qb p ≃ₐ[K] Qb p) {w : Qb p} (hw : w ∈ R) : σ w ∈ R := by
  obtain ⟨-, co, -, -, -, -, hβ, -, -, -, -, -, rfl⟩ := mo
  have k : ∀ P : (Qb p)[X], (∀ i, P.coeff i ∈ K) → P.eval (σ w) = σ (P.eval w) := fun P h => by
    rw [eval_eq_sum_range, eval_eq_sum_range, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_pow, show σ (P.coeff i) = P.coeff i from σ.commutes ⟨_, h i⟩]
  refine ⟨?_, (norm_algEquiv_apply_padicAlgCl σ w).trans_lt hw.2⟩
  have := congrArg σ hw.1
  simp only [eval_add, eval_pow, eval_mul, eval_C, map_add, map_mul, map_pow, map_zero, show σ β = β from σ.commutes ⟨_, hβ⟩] at this ⊢
  rwa [k S fun i => (co i).1, k Ψ fun i => (co i).2.1]

theorem c2_mod (ba : Ba K E ϖ) (mo : IsModelPolynomialWithSmallRoots K E b n d β S Ψ R) (bd : Bd p E b d c i 0 M (n / E) γ) (ap : HasRootOfUnityLeadingTerms K ϖ c M γ a Ψ t) (h0 : β₀ ∈ K) (hβ : ValuationAtLeast₂ (β / β₀ ^ p ^ i - 1) γ)
    (h : ‖(p : Qb p)‖ ≤ (p : ℝ) ^ (-γ) ∧ (p : ℝ) ^ (-γ) < 1) {F₁ F₂ : IntermediateField K (Qb p)} (l : F₁ ≤ F₂) {w w' D ω : Qb p} (hw : w ∈ R) (hw' : w' ∈ R) (w1 : w ∈ F₁)
    {τ : Qb p ≃ₐ[K] Qb p} (hτ : ∀ x ∈ F₁, τ x = x) (hω : IsPrimitiveRoot ω d) (eD : D ^ (p ^ b - 1) * (derivative S).eval w ^ p ^ b = -β * (derivative Ψ).eval w) {A : (Qb p)[X]}
    (hA : ∀ i, A.coeff i ∈ F₁ ∧ ‖A.coeff i‖ ≤ 1) (eA : ValuationAtLeast₂ (w' - w - D - D ^ 2 * A.eval D) (1 / 4)) :
    HasValuationEq D (n / E / (p ^ b - 1)) ∧ ‖(derivative S).eval w‖ = 1 ∧ ‖(derivative Ψ).eval w‖ = 1 ∧ (derivative S).eval w ∈ F₁ ∧ (derivative Ψ).eval w ∈ F₁ ∧ (derivative a).eval w ∈ F₁ ∧
    (derivative Ψ).eval w ∈ approximatePowersSubring F₂ (c + 1) h ∧ ϖ ^ (p ^ c * M) * (derivative a).eval w ∈ approximatePowersSubring F₂ (c + 1) h ∧ ‖ϖ ^ (p ^ c * M) * (derivative a).eval w * D - t 1 * (w' - w)‖ < ‖D‖ ∧
    ‖ϖ ^ (p ^ c * M) * (a.eval w' - a.eval w)‖ ≤ 1 ∧ (τ D = ω * D → ∀ j k, k ≤ c → j * p ^ k ≡ 1 [MOD d] → ‖c2P τ ω d j (a.eval w' - a.eval w - (derivative a).eval w * D)‖ ≤ 1) := by
  obtain ⟨μ0, μ1, q2, -, pd⟩ := c2_num ba mo
  obtain ⟨b0, co, -, S1, -, Ψ1, -, vβ, -, -, -, -, rfl⟩ := mo
  obtain ⟨ci, ib, cd, -, bd⟩ := bd
  obtain ⟨n1, -, -, n4⟩ := bd _ rfl
  have ne := c2_e (c := c) (M := M) ba
  have γ0 := c2_r1.1 h.2
  have eK : ϖ ^ (p ^ c * M) ∈ K := pow_mem ba.2.2.2.1 _
  have N0 : 0 ≤ (p : ℝ) ^ c * M / E := by positivity
  have e1 : ‖ϖ ^ (p ^ c * M)‖ ≤ 1 := by rw [ne]; simpa using (prime_rpow_neg_le_rpow_neg_iff (p := p)).2 N0
  have hK := ba.2.2.1
  unfold HasRootOfUnityLeadingTerms at ap
  generalize ϖ ^ (p ^ c * M) = e at *
  generalize (p : ℝ) ^ c * M / E = N at *
  generalize (n / E : ℝ) = μ at *
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have e0 : e ≠ 0 := norm_pos_iff.1 (ne ▸ Real.rpow_pos_of_pos p0 _)
  have β0 : β ≠ 0 := norm_pos_iff.1 (vβ ▸ Real.rpow_pos_of_pos p0 _)
  have iK : ∀ x ∈ K, x ∈ F₁.toSubring := fun x hx => F₁.algebraMap_mem ⟨x, hx⟩
  have uS : ‖(derivative S).eval w‖ = 1 := S1 ▸ c2_eq (S1 ▸ c2_d1 (fun i => (co i).2.2.1) hw.2)
  have uΨ : ‖(derivative Ψ).eval w‖ = 1 := Ψ1 ▸ c2_eq (Ψ1 ▸ c2_d1 (fun i => (co i).2.2.2) hw.2)
  have q1 : 1 < p ^ b := Nat.one_lt_pow b0 hp.out.one_lt
  have vD : ‖D‖ = (p : ℝ) ^ (-(μ / (p ^ b - 1))) := by
    have := congrArg norm eD
    rw [norm_mul, norm_mul, norm_pow, norm_pow, uS, uΨ, norm_neg, vβ, one_pow, mul_one, mul_one] at this
    rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) (show p ^ b - 1 ≠ 0 by omega), this, prime_rpow_neg_pow, Nat.cast_sub q1.le]
    push_cast
    rw [mul_div_cancel₀ _ (by linarith)]
  have D1 : ‖D‖ < 1 := vD ▸ c2_r1.2 (div_pos μ0 (by linarith))
  have D0 : 0 < ‖D‖ := vD ▸ Real.rpow_pos_of_pos p0 _
  have aW : ∀ m, (C e * a).coeff m ∈ approximatePowersSubring F₂ (c + 1) h := fun m => by rw [coeff_C_mul]; exact c2_nr (c2_tw hK (ap m).2.1) (ap m).2.2.1
  have ΨW : ∀ m, Ψ.coeff m ∈ approximatePowersSubring F₂ (c + 1) h := fun m => by obtain ⟨s, s1, s2⟩ := (ap m).2.2.2; exact c2_nr (c2_tw hK s1) s2
  have κ1 := norm_eq_one_of_norm_sub_one_lt_one₆ (hβ.trans_lt h.2)
  have wW : w ∈ approximatePowersSubring F₂ (c + 1) h := by
    refine c2_inv ΨW Ψ1 hw.2 ?_
    have e2 : (S.eval w ^ p ^ (b - i) / β₀) ^ p ^ i = -Ψ.eval w * (β / β₀ ^ p ^ i) := by
      have := hw.1
      simp only [eval_add, eval_pow, eval_mul, eval_C] at this
      rw [div_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel ib, eq_neg_of_add_eq_zero_left this]; ring
    have := pow_prime_pow_mem_approximatePowersSubring (h := h) (div_mem (pow_mem (l (eval_mem_subring_of_coeff_mem (fun i => iK _ (co i).1) w1)) (p ^ (b - i))) (l (iK _ h0))) (show c + 1 ≤ i from ci) (by
      rw [e2]; exact r2_mul (by rw [norm_neg]; exact r2_O.1 (eval_mem_subring_of_coeff_mem (T := (algebraicIntegerValuationSubring p).toSubring) (fun i => r2_O.2 (co i).2.2.2) (r2_O.2 hw.2.le))) κ1.le)
    have := neg_mem (mul_mem this (inv_mem_approximatePowersSubring_of_norm_one (c2_nr (one_mem _) hβ) κ1).1)
    rwa [e2, mul_inv_cancel_right₀ (fun d => by simp [d] at κ1), neg_neg] at this
  have da : e * (derivative a).eval w = (derivative (C e * a)).eval w := by simp
  refine ⟨vD, uS, uΨ, eval_mem_subring_of_coeff_mem (coeff_derivative_mem_subring₂ fun i => iK _ (co i).1) w1, eval_mem_subring_of_coeff_mem (coeff_derivative_mem_subring₂ fun i => iK _ (co i).2.1) w1, eval_mem_subring_of_coeff_mem (coeff_derivative_mem_subring₂ fun i => iK _ (ap i).1) w1,
    eval_mem_subring_of_coeff_mem (coeff_derivative_mem_subring₂ ΨW) wW, da ▸ eval_mem_subring_of_coeff_mem (coeff_derivative_mem_subring₂ aW) wW, ?_, ?_, fun hD j k kc jk => ?_⟩
  · have a1 := norm_add_lt_of_lt_of_lt (c2_d1 (fun i => (aW i).1) hw.2) ((ap 1).2.2.1.trans_lt h.2)
    rw [coeff_C_mul, sub_add_sub_cancel, ← da] at a1
    have a2 : ‖D ^ 2 * A.eval D‖ < ‖D‖ := (r2_mul le_rfl (r2_O.1 (eval_mem_subring_of_coeff_mem (T := (algebraicIntegerValuationSubring p).toSubring) (fun i => r2_O.2 (hA i).2) (r2_O.2 D1.le)))).trans_lt (by
      rw [sq, norm_mul]; exact mul_lt_of_lt_one_left D0 D1)
    have a3 := norm_add_lt_of_lt_of_lt (eA.trans_lt (vD ▸ prime_rpow_neg_lt_rpow_neg_iff.2 (by rw [div_lt_iff₀ (by linarith)]; linarith))) a2
    exact (norm_sub_lt_of_lt_of_lt₂ (a := (e * (derivative a).eval w - t 1) * D) (by rw [norm_mul]; exact mul_lt_of_lt_one_left D0 a1)
      ((r2_mul le_rfl (c2_t1 (ap 1).2.1)).trans_lt a3)).trans_eq' (congrArg _ (by ring))
  · have := fun x (hx : ‖x‖ < 1) => r2_O.1 (eval_mem_subring_of_coeff_mem (T := (algebraicIntegerValuationSubring p).toSubring) (fun i => r2_O.2 (aW i).1) (r2_O.2 hx.le))
    simpa [mul_sub] using r2_sub (this w' hw'.2) (this w hw.2)
  · refine c2_exp hω pd (hK _ (padicElementCondition_of_pow_eq_one pd hω.1)) (T := F₁.toSubring ⊓ (algebraicIntegerValuationSubring p).toSubring) (fun x hx => ⟨hτ x hx.1, r2_O.1 hx.2⟩) ⟨iK _ eK, r2_O.2 e1⟩ e0
      (fun i => ⟨mul_mem (iK _ eK) (iK _ (ap i).1), r2_O.2 (by simpa using (aW i).1)⟩) (fun i => ⟨(hA i).1, r2_O.2 (hA i).2⟩) ⟨w1, r2_O.2 hw.2.le⟩ hw'.2.le D1.le hD
      (eA.trans (ne ▸ prime_rpow_neg_le_rpow_neg_iff.2 (by linarith))) (fun m hm => ?_) kc jk
    rw [vD, ne, prime_rpow_neg_pow, prime_rpow_neg_le_rpow_neg_iff, ← mul_div_assoc, le_div_iff₀ (by linarith)]
    have : (d : ℝ) < m * p ^ c := by exact_mod_cast hm
    exact le_of_mul_le_mul_right (a := (p : ℝ) ^ c) (by nlinarith) (by positivity)
end

theorem c2_of : R1 → R2 → LoneTermRamifies → C2 := by
  intro _ r2 ca p hp K E ϖ Z b n d β S Ψ R ba zp mo c i M γ a t S₁ Ψ₁ R₁ a₁ t₁ β₀ h0 mo₁ bd ap ap₁ hβ w hw w' hw' z hz z' hz' e n0 n1 ve Y hY
  obtain ⟨-, f1, df, f2, τ, τZ, τw, ω, hω, r⟩ := r2 p K E ϖ Z b n d β S Ψ R ba zp mo w hw
  obtain ⟨D, DF, hD, eD, A, hA, eA⟩ := r w' hw' n0
  obtain ⟨tr, -, -, -, τ₁, -, -, ω₁, -, r⟩ := r2 p K E ϖ Z b n d β S₁ Ψ₁ R₁ ba zp mo₁ z hz
  obtain ⟨D₁, DF₁, -, eD₁, A₁, hA₁, eA₁⟩ := r z' hz' n1
  obtain ⟨μ0, μ1, q2, pq, pd⟩ := c2_num ba mo
  obtain ⟨ci, ib, cd, pM, bd'⟩ := id bd
  obtain ⟨b1, b2, b3, -⟩ := bd' _ rfl
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hK := ba.2.2.1
  have ωK := hK _ (padicElementCondition_of_pow_eq_one pd hω.1)
  rw [Nat.cast_zero, add_zero, mul_div_assoc] at b2 b3
  have γ0 : 0 < γ := lt_trans (by positivity) b2
  have N0 : 0 < (p : ℝ) ^ c * M / E := by
    have : M ≠ 0 := fun h => pM (h ▸ dvd_zero _)
    have := ba.2.1
    positivity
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
  obtain ⟨vD, uS, uΨ, mS, mΨ, ma, ΨW, aW, a1, a2, a3⟩ := c2_mod ba mo bd ap h0 hβ h l hw hw' (mem_adjoin_simple_self K w) hτ hω eD hA eA
  obtain ⟨vD₁, uS₁, uΨ₁, mS₁, mΨ₁, ma₁, ΨW₁, aW₁, c1, c2, c3⟩ := c2_mod ba mo₁ bd ap₁ h0 hβ h l hz hz' zw hτ hω eD₁ (e ▸ hA₁) eA₁
  have ev : ∀ P : (Qb p)[X], (∀ m, P.coeff m ∈ K) → ∀ x ∈ adjoin K R, P.eval x ∈ adjoin K R := fun P hP x hx =>
    eval_mem_subring_of_coeff_mem (T := (adjoin K R).toSubring) (fun m => (adjoin K R).algebraMap_mem ⟨_, hP m⟩) hx
  have AF : a.eval w' - a.eval w - a₁.eval z' + a₁.eval z ∈ adjoin K R := add_mem (sub_mem (sub_mem (ev a (fun m => (ap m).1) _ (sR _ hw')) (ev a (fun m => (ap m).1) _ (sR _ hw)))
    (ev a₁ (fun m => (ap₁ m).1) _ (sR₁ _ hz'))) (ev a₁ (fun m => (ap₁ m).1) _ (sR₁ _ hz))
  have ne := c2_e (c := c) (M := M) ba
  have β0 : β ≠ 0 := norm_pos_iff.1 (mo.2.2.2.2.2.2.2.1 ▸ Real.rpow_pos_of_pos p0 _)
  have D0 : D ≠ 0 := norm_pos_iff.1 (vD ▸ Real.rpow_pos_of_pos p0 _)
  have z1 : ∀ {x : Qb p}, ‖x‖ = 1 → x ≠ 0 := fun h d => by simp [d] at h
  generalize (derivative S).eval w = s, (derivative Ψ).eval w = ψ, (derivative a).eval w = α, (derivative S₁).eval z = s₁, (derivative Ψ₁).eval z = ψ₁, (derivative a₁).eval z = α₁ at *
  obtain ⟨u, rfl⟩ : ∃ u, D₁ = u * D := ⟨D₁ / D, by field_simp⟩
  have uF : u ∈ adjoin K R := by simpa [D0] using div_mem DF₁ DF
  have DD : ‖u * D‖ = ‖D‖ := vD₁.trans vD.symm
  have u1 : ‖u‖ = 1 := by rwa [norm_mul, mul_eq_right₀ (norm_ne_zero_iff.2 D0)] at DD
  have eu : u ^ (p ^ b - 1) = ψ₁ / ψ * (s / s₁) ^ p ^ b := by
    have := z1 uΨ
    have := z1 uS₁
    rw [div_pow]
    field_simp
    refine mul_left_cancel₀ β0 ?_
    rw [mul_pow] at eD₁
    linear_combination (u ^ (p ^ b - 1) * s₁ ^ p ^ b) * eD - s ^ p ^ b * eD₁
  have τu : τ u = u := (div_eq_one_iff_eq (z1 u1)).1 (eq_one_of_pow_eq_one_of_norm_sub_one_lt₄ pq (by
    rw [div_pow, ← map_pow, hτ _ (eu ▸ mul_mem (div_mem mΨ₁ mΨ) (pow_mem (div_mem mS mS₁) _)), div_self (pow_ne_zero _ (z1 u1))])
    (by rw [div_sub_one (z1 u1), norm_div, u1, div_one]; exact c2_res hK τ u1.le))
  have hD₁ : τ (u * D) = ω * (u * D) := by rw [map_mul, τu, hD]; ring
  have q0 : p ^ b ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have uW : u ∈ approximatePowersSubring (adjoin K R) (c + 1) h := by
    have := mul_mem (mul_mem (pow_prime_pow_mem_approximatePowersSubring (h := h) (mul_mem uF (div_mem (l mS₁) (l mS))) (show c + 1 ≤ b by omega) (by simp [u1, uS, uS₁])) ΨW) (inv_mem_approximatePowersSubring_of_norm_one ΨW₁ uΨ₁).1
    rwa [mul_pow, ← mul_pow_sub_one q0 u, eu, mul_assoc u, mul_assoc (ψ₁ / ψ), ← mul_pow, div_mul_div_cancel₀ (z1 uS₁), div_self (z1 uS), one_pow, mul_one, mul_assoc u,
      div_mul_cancel₀ _ (z1 uΨ), mul_inv_cancel_right₀ (z1 uΨ₁)] at this
  have κ1 := norm_eq_one_of_norm_sub_one_lt_one₆ (hβ.trans_lt h.2)
  have vX : ‖ϖ ^ (p ^ c * M) * (α * D - α₁ * (u * D))‖ = ‖D‖ := by
    have := ve.trans vD.symm
    rw [← this]
    exact c2_eq (((norm_sub_lt_of_lt_of_lt₂ a1 (c1.trans_eq DD)).trans_eq this.symm).trans_eq' (congrArg _ (by ring)))
  obtain ⟨y, yF, hy⟩ := (inv_mem_approximatePowersSubring_of_norm_one (neg_mem (mul_mem (sub_mem aW (mul_mem aW₁ uW)) (inv_mem_approximatePowersSubring_of_norm_one (mul_mem (c2_nr (one_mem _) hβ) ΨW) (by rw [norm_mul, κ1, uΨ, mul_one])).1)) (by
    rw [norm_neg, norm_mul, norm_inv, norm_mul, κ1, uΨ, mul_one, inv_one, mul_one, ← mul_eq_right₀ (norm_ne_zero_iff.2 D0), ← norm_mul, ← vX]; congr 1; ring)).2
  have fx := c2_fix hω pd ωK l (f1 ▸ q0) (f1 ▸ f2) hτ DF D0 hD
  have e3 : ‖ϖ ^ (p ^ c * M) * (a.eval w' - a.eval w - a₁.eval z' + a₁.eval z)‖ ≤ 1 := (r2_sub a2 c2).trans_eq' (congrArg _ (by ring))
  have key : ∀ j k, k ≤ c → j * p ^ k ≡ 1 [MOD d] → ‖c2P τ ω d j (a.eval w' - a.eval w - a₁.eval z' + a₁.eval z) - if 1 ≡ j [MOD d] then α * D - α₁ * (u * D) else 0‖ ≤ 1 := fun j k kc jk => by
    rw [← eigenprojection_apply_eigenvector hω pd ωK j 1 (by rw [map_sub, map_mul, map_mul τ α₁, hD, hD₁, hτ _ ma, hτ _ ma₁]; ring), ← map_sub]
    refine (r2_sub (a3 hD j k kc jk) (c3 hD₁ j k kc jk)).trans_eq' ?_
    rw [← map_sub]; congr 2; ring
  have k1 := key 1 0 (by omega) (by simp [Nat.ModEq])
  rw [if_pos (Nat.ModEq.refl _)] at k1
  generalize a.eval w' - a.eval w - a₁.eval z' + a₁.eval z = Δ at *
  obtain ⟨U, hU⟩ : ∃ U : Qb p, U ^ p - U = τ Δ - Δ := by
    obtain ⟨U, hU⟩ := IsAlgClosed.exists_root (X ^ p - (X + C (τ Δ - Δ))) (by
      rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_add_C, degree_X_pow]; exact_mod_cast hp.out.one_lt), degree_X_pow]; exact_mod_cast hp.out.ne_zero)
    exact ⟨U, by simp only [IsRoot, eval_sub, eval_add, eval_pow, eval_X, eval_C] at hU; linear_combination hU⟩
  have pN := Real.rpow_pos_of_pos p0 (-((p : ℝ) ^ c * M / E))
  obtain ⟨g, g1, g2⟩ := ca p K E ϖ _ _ τ d c M _ _ γ ω Δ (((D * s) ^ p ^ (b - i) / β₀) ^ p ^ (i - (c + 1)) * y) _ U (fun j => c2P τ ω d j Δ) ba df l (f1 ▸ f2) fx hω
    (fun h => ((Nat.Prime.dvd_mul hp.out).1 h).elim pd pM) cd AF (mul_mem (pow_mem (div_mem (pow_mem (mul_mem DF (l mS)) _) ((adjoin K R).algebraMap_mem ⟨_, h0⟩)) _) yF)
    (fun j => mul_inv_cancel_left₀ (z1 (padicAlgCl_norm_natCast_eq_one pd)) _) γ0 b1 (by rwa [norm_mul, ne, ← le_div_iff₀' pN, one_div, ← Real.rpow_neg p0.le] at e3)
    (fun j k k0 kc jk => by
      have := key j k kc jk
      rw [if_neg fun h => ?_] at this
      · simpa [ValuationAtLeast₂] using this
      have a := Nat.one_lt_pow (show k ≠ 0 by omega) hp.out.one_lt
      have a' := (Nat.pow_le_pow_right hp.out.pos kc).trans_lt cd
      have := ((h.mul_right _).trans jk).eq_of_lt_of_lt (by omega) (by omega)
      omega)
    (k1.trans_eq (by simp)) (hy.trans_eq' (by
      have := z1 uΨ
      rw [sub_sub_cancel, mul_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel ci, div_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel ib, mul_pow, ← mul_pow_sub_one q0 D, mul_assoc D, eD, ← div_div]
      congr 3
      field_simp)) b2 N0 (fun h => by
      have a := r2_sub h (k1.trans (by simpa using (prime_rpow_neg_le_rpow_neg_iff (p := p) (x := 0)).2 (show -((p : ℝ) ^ c * M / E / p + p ^ c * (n / E / p ^ b)) ≤ 0 from neg_nonpos.2 (by positivity))))
      rw [sub_sub_cancel, ← mul_le_mul_iff_right₀ pN, ← Real.rpow_add p0, ← ne, ← norm_mul, vX, vD, ← neg_add, prime_rpow_neg_le_rpow_neg_iff] at a
      rw [mul_sub, mul_one_div] at b3
      linarith) hU
  obtain ⟨σ, s1, s2, s3⟩ := c2_as hK zp.1 τZ (fun a h => (fx a h).1) g1 AF hY hU (by rw [ne]; exact (c2_r1.2 N0).le) (by rw [ne, norm_prime_eq_rpow_neg_one₂, prime_rpow_neg_le_rpow_neg_iff]; linarith) e3 g2
  exact ⟨σ, s1, fun x hx => s2 x (hx.elim (sR x) (sR₁ x)), s3⟩
end ProPGrothendieck.CurveTowers.R
