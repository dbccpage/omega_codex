import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.MooreUniqueness.SteinbergIdentity
namespace AbsoluteGrothendieck.LocalSteinbergForms.MooreSteinbergUniqueness₂
noncomputable section
open AbsoluteGrothendieck.LocalSteinbergForms.SteinbergSymbolBasics
variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K] {ρ : ℝ} {e : ℕ} {ζ : K}
  {b : UnitsModPowers K p →+ UnitsModPowers K p →+ ZMod p}

theorem uniformizer_ne_zero_of_base (B : Base p K ρ e ζ) {π : K} (hπ : ‖π‖ = ρ) : π ≠ 0 := by
  rintro rfl; rw [norm_zero] at hπ; exact B.pos.ne hπ

theorem one_le_prime_mul_of_base (B : Base p K ρ e ζ) : 1 ≤ p * e :=
  Nat.one_le_iff_ne_zero.2 (mul_ne_zero (Fact.out : p.Prime).ne_zero (by have := B.e_pos; omega))

theorem exists_powerClass_eq_zsmul_uniformizer_add_unit (B : Base p K ρ e ζ) {π : K} (hπ : ‖π‖ = ρ) {x : K} (hx : x ≠ 0) {n : ℤ}
    (hn : ‖x‖ = ρ ^ n) : ∃ u : K, u ≠ 0 ∧ ‖u‖ = 1 ∧ cl p x = n • cl p π + cl p u := by
  have hπ0 := uniformizer_ne_zero_of_base B hπ
  have hπn : π ^ n ≠ 0 := zpow_ne_zero _ hπ0
  refine ⟨x / π ^ n, div_ne_zero hx hπn, ?_, ?_⟩
  · rw [norm_div, norm_zpow, hπ, hn, div_self (zpow_pos B.pos _).ne']
  · rw [← cl_zpow, ← cl_mul hπn (div_ne_zero hx hπn), mul_div_cancel₀ _ hπn]

theorem steinberg_criticalLevel_eq_valuation_mul (hp : Odd p) (hb : Steinberg p b) (F : Fil p K ρ e ζ) {w : UnitsModPowers K p}
    (hw : w ∈ U p K ρ (p * e)) {π : K} (hπ : ‖π‖ = ρ) {x : K} (hx : x ≠ 0) {n : ℤ}
    (hn : ‖x‖ = ρ ^ n) : b w (cl p x) = n * b w (cl p π) := by
  obtain ⟨u, -, hu, h⟩ := exists_powerClass_eq_zsmul_uniformizer_add_unit F.toBase hπ hx hn
  rw [h, map_add, map_zsmul, zsmul_eq_mul,
    steinberg_unitFiltration_orthogonal hp hb F.toFilB F.pos F.lt (p * e) 1 (one_le_prime_mul_of_base F.toBase) le_rfl (by omega) w hw _ (F.units u hu),
    add_zero]

theorem steinberg_uniformizer_eq_zero_of_succ_level (hb : Steinberg p b) (F : Fil p K ρ e ζ) {π : K} (hπ : ‖π‖ = ρ) (a : ℕ) (ha : 1 ≤ a)
    (haN : a < p * e) (h : ∀ w ∈ U p K ρ (a + 1), b (cl p π) w = 0) :
    ∀ w ∈ U p K ρ a, b (cl p π) w = 0 := by
  intro w hw
  by_cases hd : p ∣ a
  · exact h w (F.step a (by omega) haN hd hw)
  obtain ⟨x, hx, rfl⟩ := (mem_U F.pos F.lt ha).1 hw
  have hπ0 := uniformizer_ne_zero_of_base F.toBase hπ
  have hπa : ‖π ^ a‖ = ρ ^ a := by rw [norm_pow, hπ]
  have hρa : 0 < ρ ^ a := pow_pos F.pos a
  obtain ⟨z, hz, hz'⟩ := F.perf (x / π ^ a) (by rw [norm_div, hπa, div_le_one hρa]; exact hx)
  have hz'' : ‖x / π ^ a - z ^ p‖ ≤ ρ := by
    simpa using norm_le_of_lt_nat F.toBase (n := 0) (by simpa using hz')
  have htn : ‖z ^ p * π ^ a‖ ≤ ρ ^ a := by
    rw [norm_mul, norm_pow, hπa]; exact mul_le_of_le_one_left hρa.le (pow_le_one₀ (norm_nonneg _) hz)
  have hxt : ‖x - z ^ p * π ^ a‖ ≤ ρ ^ (a + 1) := by
    have : x - z ^ p * π ^ a = π ^ a * (x / π ^ a - z ^ p) := by field_simp
    rw [this, norm_mul, hπa, pow_succ]; exact mul_le_mul_of_nonneg_left hz'' hρa.le
  have ht1 : 1 - z ^ p * π ^ a ≠ 0 := one_sub_ne (norm_lt_one_of_norm_le_pow F.pos F.lt ha htn)
  have hq : ‖(x - z ^ p * π ^ a) / (1 - z ^ p * π ^ a)‖ ≤ ρ ^ (a + 1) := by
    rw [norm_div, norm_one_sub (norm_lt_one_of_norm_le_pow F.pos F.lt ha htn), div_one]; exact hxt
  have e1 : 1 - x = (1 - z ^ p * π ^ a) * (1 - (x - z ^ p * π ^ a) / (1 - z ^ p * π ^ a)) := by
    field_simp; ring
  rw [e1, cl_mul ht1 (one_sub_ne (norm_lt_one_of_norm_le_pow F.pos F.lt (by omega) hq)), map_add, h _ (cl_mem_U hq), add_zero]
  by_cases hz0 : z = 0
  · simp [hz0, zero_pow (Fact.out : p.Prime).ne_zero, cl_one]
  have hs := steinberg_apply_one_sub hb (z ^ p * π ^ a)
  rw [cl_mul (pow_ne_zero _ hz0) (pow_ne_zero _ hπ0), cl_pow_self, zero_add, cl_pow, map_nsmul] at hs
  simp only [AddMonoidHom.nsmul_apply, nsmul_eq_mul] at hs
  rcases mul_eq_zero.1 hs with h0 | h0
  · exact absurd ((ZMod.natCast_eq_zero_iff a p).1 h0) hd
  · exact h0

theorem steinberg_eq_zero_of_generator_uniformizer_eq_zero (hp : Odd p) (hb : Steinberg p b) (F : Fil p K ρ e ζ) {π0 : K} (hπ0 : ‖π0‖ = ρ)
    {om0 : UnitsModPowers K p} (hmem : om0 ∈ U p K ρ (p * e)) (hspan : ∀ w ∈ U p K ρ (p * e), ∃ s : ℕ, w = s • om0)
    (hc : b om0 (cl p π0) = 0) : ∀ X Y, b X Y = 0 := by
  have hN := one_le_prime_mul_of_base F.toBase
  have h1 : ∀ π : K, ‖π‖ = ρ → ∀ w ∈ U p K ρ (p * e), b (cl p π) w = 0 := by
    intro π hπ w hw
    obtain ⟨s, rfl⟩ := hspan w hw
    have := steinberg_criticalLevel_eq_valuation_mul hp hb F hmem hπ0 (uniformizer_ne_zero_of_base F.toBase hπ) (n := 1) (by rw [hπ, zpow_one])
    rw [steinberg_skew_symm hp hb, map_nsmul, AddMonoidHom.nsmul_apply, this, hc]; simp
  have h2 : ∀ π : K, ‖π‖ = ρ → ∀ w ∈ U p K ρ 1, b (cl p π) w = 0 := by
    intro π hπ
    have key : ∀ k a : ℕ, a + k = p * e → 1 ≤ a → ∀ w ∈ U p K ρ a, b (cl p π) w = 0 := by
      intro k
      induction k with
      | zero => intro a ha _; simp only [add_zero] at ha; subst ha; exact h1 π hπ
      | succ k ih => intro a ha ha1; exact steinberg_uniformizer_eq_zero_of_succ_level hb F hπ a ha1 (by omega) (ih (a + 1) (by omega) (by omega))
    exact key (p * e - 1) 1 (by omega) le_rfl
  have h3 : ∀ π : K, ‖π‖ = ρ → ∀ Y, b (cl p π) Y = 0 := by
    intro π hπ Y
    obtain ⟨y, hy, rfl⟩ := cl_surj Y
    obtain ⟨n, hn⟩ := F.disc y hy
    obtain ⟨u, -, hu, h⟩ := exists_powerClass_eq_zsmul_uniformizer_add_unit F.toBase hπ hy hn
    rw [h, map_add, map_zsmul, steinberg_apply_self hp hb, smul_zero, zero_add, h2 π hπ _ (F.units u hu)]
  intro X Y
  obtain ⟨x, hx, rfl⟩ := cl_surj X
  obtain ⟨n, hn⟩ := F.disc x hx
  obtain ⟨u, hu0, hu, h⟩ := exists_powerClass_eq_zsmul_uniformizer_add_unit F.toBase hπ0 hx hn
  have hu' : cl p u = cl p (π0 * u) - cl p π0 := by
    rw [cl_mul (uniformizer_ne_zero_of_base F.toBase hπ0) hu0]; abel
  have hπu : ‖π0 * u‖ = ρ := by rw [norm_mul, hπ0, hu, mul_one]
  rw [h, hu', map_add, map_sub, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.sub_apply,
    h3 _ hπ0, h3 _ hπu]
  simp [h3 _ hπ0]
end
end AbsoluteGrothendieck.LocalSteinbergForms.MooreSteinbergUniqueness₂
