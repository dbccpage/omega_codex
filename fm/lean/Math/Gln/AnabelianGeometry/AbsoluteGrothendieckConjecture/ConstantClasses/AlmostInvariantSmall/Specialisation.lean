import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.All
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.AlmostInvariantSmall.GenericPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.AlmostInvariantSmall.ClosedSubfieldCoefficients

namespace AbsoluteGrothendieck.ConstantClassPlane.AlmostInvariantSmall₂

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.R AbsoluteGrothendieck.UniformSenBounds.Core MvPowerSeries Filter Topology

noncomputable section

section Gen
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] {r ρ : ℝ}

theorem restrictScaledAtY_one (cs y0 : K) : restrictScaledAtY cs y0 1 = 1 := by
  rw [← ex_zero, restrictScaledAtY_ex, mul_zero, exp1_zero, mul_one, tsum_eq_single 0]
  · simp
  · intro j hj; simp [hj]

theorem tsum_exp_ne_zero_and_norm_lt_one (hr : 0 < r) (hρ : 0 < ρ) {cs y0 b c : K} (hc : ‖cs‖ = r) (hy : ‖y0‖ ≤ ρ)
    (hT : T2 r ρ (ex b c)) (h1 : g2 r ρ (ex b c - 1) < 1) :
    (∑' j : ℕ, (c * y0) ^ j / (j.factorial : K)) ≠ 0 ∧
      ∀ n : ℕ, 1 ≤ n → ‖(cs * b) ^ n / (n.factorial : K)‖ < 1 := by
  obtain ⟨S, hS⟩ := T2_ring (K := K) hr hρ
  have hone : T2 r ρ (1 : IteratedPowerSeries K) := (hS _).1 S.one_mem
  have hT1 : T2 r ρ (ex b c - 1) := (hS _).1 (S.sub_mem ((hS _).2 hT) S.one_mem)
  refine ⟨fun h0 => ?_, fun n hn => ?_⟩
  · have := norm_coeff_restrictScaledAtY_le hr hρ hc hy hT1 0
    rw [restrictScaledAtY_sub hr hρ hy hT hone, restrictScaledAtY_ex, h0, restrictScaledAtY_one] at this
    simp at this
    linarith
  · have := g2_le hr hρ hT1 n 0
    have e : co (ex b c - 1) n 0 = b ^ n / (n.factorial : K) := by
      have e1 := co_ex b c n 0
      simp only [co, map_sub] at e1 ⊢
      rw [e1, PowerSeries.coeff_one, if_neg (by omega)]
      simp
    rw [e, pow_zero, mul_one] at this
    rw [mul_pow, mul_div_assoc, norm_mul, norm_pow, hc, mul_comm]
    linarith

theorem exists_restrictScaledAtY_gaussNorm_eq_pair (hr : 0 < r) (hρ : 0 < ρ) {cs d : K} (hc : ‖cs‖ = r) (hdn : ‖d‖ = ρ) {y : ℕ → K}
    (hy : ∀ l, ‖y l‖ = 1) (hd : ∀ k l, k ≠ l → ‖y k - y l‖ = 1) {f g : IteratedPowerSeries K} (hf : T2 r ρ f) (hg : T2 r ρ g)
    (hf0 : 0 < g2 r ρ f) (hg0 : 0 < g2 r ρ g) :
    ∃ l, polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (restrictScaledAtY cs (d * y l) f) = g2 r ρ f ∧
      polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) (restrictScaledAtY cs (d * y l) g) = g2 r ρ g := by
  obtain ⟨S, hS⟩ := T2_ring (K := K) hr hρ
  have hfg : T2 r ρ (f * g) := (hS _).1 (S.mul_mem ((hS _).2 hf) ((hS _).2 hg))
  obtain ⟨l, hl⟩ := exists_gaussNorm_le_restrictScaledAtY hr hρ hc hdn hy hd hfg (by rw [g2_mul hr hρ hf hg]; positivity)
  have hy0 : ‖d * y l‖ ≤ ρ := by rw [norm_mul, hdn, hy, mul_one]
  rw [g2_mul hr hρ hf hg, restrictScaledAtY_mul hr hρ hy0 hf hg, polyradiusGaussNorm_mul (fun _ => one_pos)
    (restrictScaledAtY_tate hr hρ hc hy0 hf) (restrictScaledAtY_tate hr hρ hc hy0 hg)] at hl
  have h1 := restrictScaledAtY_gauss_le hr hρ hc hy0 hf
  have h2 := restrictScaledAtY_gauss_le hr hρ hc hy0 hg
  have h3 := polyradiusGaussNorm_nonneg (fun _ : Fin 1 => (1 : ℝ)) (restrictScaledAtY cs (d * y l) f)
  have h4 := polyradiusGaussNorm_nonneg (fun _ : Fin 1 => (1 : ℝ)) (restrictScaledAtY cs (d * y l) g)
  refine ⟨l, le_antisymm h1 ?_, le_antisymm h2 ?_⟩
  · exact le_of_mul_le_mul_right (hl.trans (mul_le_mul_of_nonneg_left h2 h3)) hg0
  · exact le_of_mul_le_mul_left (hl.trans (mul_le_mul_of_nonneg_right h1 h4)) hf0
end Gen

variable {p : ℕ} [Fact p.Prime] {h : ℕ} (D : PB p h)

theorem exists_one_variable_almost_invariant (n : ℕ) (a : Fin h → ℤ_[p]) {g k : IteratedPowerSeries D.K} (hg : D.IsConvergentOverSubfield n g) (hk : D.IsConvergentOverSubfield n k)
    (hg0 : 0 < D.ga n g) (hk0 : 0 < D.ga n k) {ε : ℝ} (hε : ε < 1)
    (hyp : ∀ σ : D.Γ, D.InLevelSublattice n (D.act σ a - a) →
      D.ga n (D.a2 σ g * D.br (D.act σ a - a) * k - g * D.a2 σ k) ≤ ε * (D.ga n g * D.ga n k))
    {Lb : ℝ} (hLb1 : 1 ≤ Lb) (hLb : D.r n * ‖D.β a‖ / expConvergenceRadius p ≤ Lb) :
    ∃ u : ℕ → D.K, (∀ j, u j ∈ D.F) ∧ (1 < D.r n * ‖D.β a‖ → ‖u 1‖ * D.r n ^ 1 = D.r n * ‖D.β a‖) ∧
      (∀ N : ℕ, (∀ b : D.K, ‖b‖ = D.r n * ‖D.β a‖ → 1 < ‖b ^ N / (N.factorial : D.K)‖) →
        ∃ j, 1 ≤ j ∧ j ≤ N ∧ 1 < ‖u j‖ * D.r n ^ j * Lb ^ N) ∧
      ∀ σ : D.Γ, D.InLevelSublattice n (D.act σ a - a) → ‖D.ck σ ^ 1 * σ • u 1 - u 1‖ * D.r n ^ 1 ≤ ε ∧
        ∀ j, ‖D.ck σ ^ j * σ • u j - u j‖ * D.r n ^ j ≤ Lb ^ j * ε := by
  have hr := D.r_pos n
  have hρ := D.ρ_pos n
  obtain ⟨cs, hcF, hc0, hc, -⟩ := D.r_val n
  obtain ⟨y, hy, hyd⟩ := D.gen
  have hdn : ‖((p : D.K) ^ n)⁻¹‖ = D.ρ n := by
    rw [norm_inv, norm_pow, D.norm_p, inv_pow, inv_inv]; rfl
  obtain ⟨l, hlg, hlk⟩ := exists_restrictScaledAtY_gaussNorm_eq_pair hr hρ hc hdn (fun l => (hy l).2.1) hyd hg.1 hk.1 hg0 hk0
  generalize hy0 : ((p : D.K) ^ n)⁻¹ * y l = y0 at hlg hlk
  have hyn : ‖y0‖ ≤ D.ρ n := by rw [← hy0, norm_mul, hdn, (hy l).2.1, mul_one]
  have hyF : y0 ∈ D.F := hy0 ▸ mul_mem (inv_mem (pow_mem (natCast_mem _ p) n)) (hy l).1
  have hgT := restrictScaledAtY_tate hr hρ hc hyn hg.1
  have hkT := restrictScaledAtY_tate hr hρ hc hyn hk.1
  have hne : ∀ f : MvPowerSeries (Fin 1) D.K, 0 < polyradiusGaussNorm (fun _ : Fin 1 => (1 : ℝ)) f → f ≠ 0 := by
    intro f hf h0; rw [h0, polyradiusGaussNorm_one_zero] at hf; exact lt_irrefl _ hf
  have hβn : ‖cs * D.β a‖ = D.r n * ‖D.β a‖ := by rw [norm_mul, hc]
  obtain ⟨v, hvF, h1, h2, h3⟩ := closedSubfield_expSeries_estimate D.norm_p D.F D.F_closed hgT hkT
    (restrictScaledAtY_mem D.F_closed hcF hyF hg.2) (restrictScaledAtY_mem D.F_closed hcF hyF hk.2)
    (hne _ (by rw [hlg]; exact hg0)) (hne _ (by rw [hlk]; exact hk0)) (mul_mem hcF (D.β_F a)) hLb1
    (fun b => (norm_pow_div_factorial_le₃ D.norm_p _ b).trans (pow_le_pow_left₀
      (div_nonneg (norm_nonneg _) (expConvergenceRadius_pos₂ p).le) (by rw [hβn]; exact hLb) b))
  have hu : ∀ j, ‖v j / cs ^ j‖ * D.r n ^ j = ‖v j‖ := fun j => by
    rw [norm_div, norm_pow, hc, div_mul_cancel₀ _ (pow_pos hr j).ne']
  refine ⟨fun j => v j / cs ^ j, fun j => div_mem (hvF j) (pow_mem hcF j), fun hX => ?_, fun N hN => ?_,
    fun σ ht => ?_⟩
  · rw [hu, h1 (by rw [hβn]; exact hX), hβn]
  · simpa only [hu] using h2 N (hN _ hβn)
  set m := MulSemiringAction.toRingHom D.Γ D.K σ with hm
  have hmn : ∀ x, ‖m x‖ = ‖x‖ := D.isom σ
  have hmc : m cs ≠ 0 := (map_ne_zero m).2 hc0
  have hmy : m y0 = y0 := by
    rw [← hy0, map_mul, map_inv₀, map_pow, map_natCast]
    congr 1; exact (hy l).2.2 σ
  obtain ⟨hbO, -, hb1⟩ := D.br_OP_and_ga_eq_one n ht
  obtain ⟨hs1, hs2⟩ := tsum_exp_ne_zero_and_norm_lt_one hr hρ hc hyn hbO.1 hb1
  have hlam : ‖D.ck σ * cs / m cs‖ = 1 := by
    rw [norm_div, norm_mul, hmn, D.norm_ck_eq_one, one_mul, div_self (norm_ne_zero_iff.2 hc0)]
  have hag := (twoVarTate_coeffMapRescale_iff_and_gaussNorm (r := D.r n) (ρ := D.ρ n) hmn (D.norm_ck_eq_one σ) g).1.2 hg.1
  have hak := (twoVarTate_coeffMapRescale_iff_and_gaussNorm (r := D.r n) (ρ := D.ρ n) hmn (D.norm_ck_eq_one σ) k).1.2 hk.1
  obtain ⟨S, hS⟩ := T2_ring (K := D.K) hr hρ
  have hA : T2 (D.r n) (D.ρ n) (coeffMapRescale m (D.ck σ) g * D.br (D.act σ a - a)) :=
    (hS _).1 (S.mul_mem ((hS _).2 hag) ((hS _).2 hbO.1))
  have hB : T2 (D.r n) (D.ρ n) (coeffMapRescale m (D.ck σ) g * D.br (D.act σ a - a) * k) :=
    (hS _).1 (S.mul_mem ((hS _).2 hA) ((hS _).2 hk.1))
  have hC : T2 (D.r n) (D.ρ n) (g * coeffMapRescale m (D.ck σ) k) := (hS _).1 (S.mul_mem ((hS _).2 hg.1) ((hS _).2 hak))
  have hle := (restrictScaledAtY_gauss_le hr hρ hc hyn ((hS _).1 (S.sub_mem ((hS _).2 hB) ((hS _).2 hC)))).trans (hyp σ ht)
  have hexT := restrictScaledAtY_tate hr hρ hc hyn hbO.1
  rw [restrictScaledAtY_sub hr hρ hyn hB hC, restrictScaledAtY_mul hr hρ hyn hA hk.1, restrictScaledAtY_mul hr hρ hyn hag hbO.1,
    restrictScaledAtY_mul hr hρ hyn hg.1 hak, restrictScaledAtY_act hr hρ hc0 hyn m hmn hmy _ hg.1,
    restrictScaledAtY_act hr hρ hc0 hyn m hmn hmy _ hk.1] at hle
  rw [PB.br, restrictScaledAtY_ex] at hle hexT
  have htw := weierstrass_degree_of_coeff_norm_eq (twF_norm hlam hmn (restrictScaledAtY cs y0 k)) hkT
  have hβ : D.ck σ * cs / m cs * m (cs * D.β a) = cs * D.β (D.act σ a - a) + cs * D.β a := by
    have e1 := (D.β_add (D.act σ a - a) a).1
    rw [sub_add_cancel, D.β_act] at e1
    have e2 : D.ck σ * m (D.β a) = D.β (D.act σ a - a) + D.β a := e1
    rw [map_mul, ← mul_add, ← e2]; field_simp
  obtain ⟨k1, k2⟩ := h3 (D.ck σ * cs / m cs) _ _ m ε (div_mem (mul_mem (D.io_mem_field _) hcF) (D.F_stab σ _ hcF))
    (tsum_mem_subfield_of_isClosed₂ D.F_closed fun j => div_mem (pow_mem (mul_mem (D.γ_F _) hyF) j) (natCast_mem _ _))
    (mul_mem hcF (D.β_F _)) (D.F_stab σ) hmn hlam hs1 hβ hexT hs2 hε
    (by rw [polyradiusGaussNorm_mul (fun _ => one_pos) hgT htw.1, htw.2.1, hlg, hlk]; exact hle)
  have hid : ∀ j, ‖D.ck σ ^ j * σ • (v j / cs ^ j) - v j / cs ^ j‖ * D.r n ^ j =
      ‖(D.ck σ * cs / m cs) ^ j * m (v j) - v j‖ := fun j => by
    have e : σ • (v j / cs ^ j) = m (v j) / m cs ^ j := by rw [← map_pow, ← map_div₀]; rfl
    rw [e, ← hc, ← norm_pow, ← norm_mul]
    congr 1
    rw [div_pow, mul_pow]; field_simp
  refine ⟨?_, fun j => ?_⟩
  · rw [hid, pow_one]; exact k1
  · rw [hid]; exact k2 j

end

end AbsoluteGrothendieck.ConstantClassPlane.AlmostInvariantSmall₂
