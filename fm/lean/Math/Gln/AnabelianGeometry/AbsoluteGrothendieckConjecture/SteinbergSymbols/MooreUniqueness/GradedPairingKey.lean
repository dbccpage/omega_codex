import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.MooreUniqueness.Vanishing
namespace AbsoluteGrothendieck.LocalSteinbergForms.MooreSteinbergUniqueness₂
noncomputable section
open AbsoluteGrothendieck.LocalSteinbergForms.SteinbergSymbolBasics
variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K] {ρ : ℝ} {e : ℕ} {ζ : K}
  {b : UnitsModPowers K p →+ UnitsModPowers K p →+ ZMod p}

theorem nsmul_powerClass_eq_mod_nsmul (w : UnitsModPowers K p) (s : ℕ) : s • w = (s % p) • w := by
  conv_lhs => rw [← Nat.mod_add_div s p]
  rw [add_nsmul, mul_comm, mul_nsmul, nsmul_self]; simp

theorem zsmul_dvd (w : UnitsModPowers K p) {n : ℤ} (h : (p : ℤ) ∣ n) : n • w = 0 := by
  obtain ⟨k, rfl⟩ := h
  rw [mul_comm, mul_zsmul, natCast_zsmul, nsmul_self, zsmul_zero]

theorem mooreSymbol_key (hp : Odd p) (hb : Steinberg p b) (F : Fil p K ρ e ζ) {om : UnitsModPowers K p}
    (hval : ∀ (x : K) (n : ℤ), x ≠ 0 → ‖x‖ = ρ ^ n → b om (cl p x) = (n : ZMod p))
    {C : K} (hC : ‖C‖ = ρ ^ (p * e)) (hom : om = cl p (1 - C)) {B : K} {j : ℕ} (hj : 1 ≤ j)
    (hjN : j < p * e) (hB : ‖B‖ = ρ ^ j) :
    ‖C / B‖ ≤ ρ ^ (p * e - j) ∧ b (cl p (1 - C / B)) (cl p (1 - B)) = ((p * e - j : ℕ) : ZMod p) := by
  have hρ := F.pos
  have hB0 : B ≠ 0 := by rintro rfl; rw [norm_zero] at hB; exact (pow_pos hρ j).ne' hB.symm
  have hC0 : C ≠ 0 := by rintro rfl; rw [norm_zero] at hC; exact (pow_pos hρ _).ne' hC.symm
  have hA : ‖C / B‖ = ρ ^ (p * e - j) := by rw [norm_div, hC, hB, pow_sub₀ _ hρ.ne' hjN.le, div_eq_mul_inv]
  refine ⟨hA.le, ?_⟩
  rw [steinberg_one_sub_one_sub_eq hp hb F.toFilB F.pos F.lt (p * e - j) j (C / B) B (by omega) hj (by omega)
    (div_ne_zero hC0 hB0) hA.le hB.le, div_mul_cancel₀ C hB0, ← hom,
    hval _ ((p * e - j : ℕ) : ℤ) (div_ne_zero hC0 hB0) (by rw [zpow_natCast]; exact hA), Int.cast_natCast]

theorem mooreSymbol_keyA (hp : Odd p) (hb : Steinberg p b) (F : Fil p K ρ e ζ) {om : UnitsModPowers K p}
    (hval : ∀ (x : K) (n : ℤ), x ≠ 0 → ‖x‖ = ρ ^ n → b om (cl p x) = (n : ZMod p))
    {C : K} (hC : ‖C‖ = ρ ^ (p * e)) (hom : om = cl p (1 - C)) {B : K} {j : ℕ} (hj : 1 ≤ j)
    (hjN : j < p * e) (hpj : ¬ p ∣ j) (hB : ‖B‖ = ρ ^ j) :
    cl p (1 - C / B) ∈ U p K ρ (p * e - j) ∧ b (cl p (1 - C / B)) (cl p (1 - B)) ≠ 0 := by
  obtain ⟨h1, h2⟩ := mooreSymbol_key hp hb F hval hC hom hj hjN hB
  refine ⟨cl_mem_U h1, ?_⟩
  rw [h2]; intro h0
  have h3 := (ZMod.natCast_eq_zero_iff _ p).1 h0
  have h4 : p ∣ p * e - (p * e - j) := Nat.dvd_sub (dvd_mul_right p e) h3
  rw [Nat.sub_sub_self hjN.le] at h4
  exact hpj h4

theorem mem_unitFiltration_of_steinberg_orthogonal (hp : Odd p) (hb : Steinberg p b) (F : Fil p K ρ e ζ) {om : UnitsModPowers K p}
    (hmem : om ∈ U p K ρ (p * e))
    (hval : ∀ (x : K) (n : ℤ), x ≠ 0 → ‖x‖ = ρ ^ n → b om (cl p x) = (n : ZMod p))
    {C : K} (hC : ‖C‖ = ρ ^ (p * e)) (hom : om = cl p (1 - C)) (a : ℕ) (w : UnitsModPowers K p) (ha : 1 ≤ a)
    (haN : a ≤ p * e) (hw : ∀ y ∈ U p K ρ a, b w y = 0) : w ∈ U p K ρ (p * e + 1 - a) := by
  have hρ := F.pos
  have hρ1 := F.lt
  have hw1 : w ∈ U p K ρ 1 := by
    obtain ⟨x, hx, rfl⟩ := cl_surj w
    obtain ⟨n, hn⟩ := F.disc x hx
    obtain ⟨π0, hπ0⟩ := F.unif
    obtain ⟨u, -, hu, h⟩ := exists_powerClass_eq_zsmul_uniformizer_add_unit F.toBase hπ0 hx hn
    have h0 := hw om (U_anti hρ hρ1 haN hmem)
    rw [steinberg_skew_symm hp hb, hval x n hx hn, neg_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    rw [h, zsmul_dvd _ h0, zero_add]
    exact F.units u hu
  have step : ∀ j, 1 ≤ j → j + a ≤ p * e → w ∈ U p K ρ j → w ∈ U p K ρ (j + 1) := by
    intro j hj hja hwj
    by_cases hd : p ∣ j
    · exact F.step j (by omega) (by omega) hd hwj
    obtain ⟨B, hB, rfl⟩ := (mem_U hρ hρ1 hj).1 hwj
    rcases hB.lt_or_eq with hlt | heq
    · exact cl_mem_U (norm_le_of_lt_nat F.toBase hlt)
    obtain ⟨h1, h2⟩ := mooreSymbol_keyA hp hb F hval hC hom hj (by omega) hd heq
    exfalso; apply h2
    rw [steinberg_skew_symm hp hb, hw _ (U_anti hρ hρ1 (by omega) h1), neg_zero]
  have key : ∀ k, k + a ≤ p * e → w ∈ U p K ρ (k + 1) := by
    intro k
    induction k with
    | zero => intro _; simpa using hw1
    | succ k ih => intro hk; exact step (k + 1) (by omega) hk (ih (by omega))
  have := key (p * e - a) (by omega)
  rwa [show p * e - a + 1 = p * e + 1 - a by omega] at this

theorem one_sub_not_mem_unitFiltration_succ (hp : Odd p) (hb : Steinberg p b) (F : Fil p K ρ e ζ) {om : UnitsModPowers K p}
    (hval : ∀ (x : K) (n : ℤ), x ≠ 0 → ‖x‖ = ρ ^ n → b om (cl p x) = (n : ZMod p))
    {C : K} (hC : ‖C‖ = ρ ^ (p * e)) (hom : om = cl p (1 - C)) (a : ℕ) (x : K) (ha : 0 < a)
    (haN : a < p * e) (hpa : ¬ p ∣ a) (hx : ‖x‖ = ρ ^ a) : cl p (1 - x) ∉ U p K ρ (a + 1) := by
  intro hmem
  obtain ⟨h1, h2⟩ := mooreSymbol_keyA hp hb F hval hC hom ha haN hpa hx
  exact h2 (steinberg_unitFiltration_orthogonal hp hb F.toFilB F.pos F.lt (p * e - a) (a + 1) (by omega) (by omega) (by omega) _ h1 _ hmem)
end
end AbsoluteGrothendieck.LocalSteinbergForms.MooreSteinbergUniqueness₂
