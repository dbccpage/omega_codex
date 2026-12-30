import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.SizeInTower
open MvPolynomial NumberField Filter
noncomputable section
namespace MumfordTateTateForms.LU.S
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw

theorem houseBound_mono {K : Type} [Field K] {s s' : ℕ} {y : 𝓞 K} (h : HouseBound s y) (hs : s ≤ s') : HouseBound s' y :=
  fun σ => (h σ).trans (pow_le_pow_right₀ (by norm_num) hs)

theorem heightBound_mono_size_level {K I J : Type} [Field K] {p : ℕ} [Fact p.Prime] {io : K →+* ℂ_[p]} {s L s' L' : ℕ}
    {w : J → MvPolynomial I K} (h : Bd io s L w) (hs : s ≤ s') (hL : L ≤ L') : Bd io s' L' w := by
  obtain ⟨N, hN, hNs, hw⟩ := h
  refine ⟨N, hN, houseBound_mono hNs hs, fun a => ⟨(hw a).1.trans hs, fun β => ?_⟩⟩
  obtain ⟨h1, y, hy, hy'⟩ := (hw a).2 β
  exact ⟨h1.trans (pow_le_pow_right₀ (Nat.one_le_cast.mpr (Fact.out : p.Prime).one_le) hL), y, houseBound_mono hy hs, hy'⟩

theorem rationalSize_mono {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}
    (hS : Std Φ K l) {p : ℕ} [Fact p.Prime] {io : ℂ →+* ℂ_[p]} {φ : RegK Φ K →+* ℂ_[p]} {s s' : ℕ} {J : Type}
    {w : J → MvPolynomial (Fin n) ℂ_[p]} (h : Rat Φ K io φ s w) (hs : s ≤ s') : Rat Φ K io φ s' w := by
  obtain ⟨u, hu, hw⟩ := h
  refine ⟨u, hu, fun a β => ?_⟩
  obtain ⟨h1, h2, f, h3, h4⟩ := hw a β
  exact ⟨h1, h2.trans (pow_le_pow_right₀ (Nat.one_le_cast.mpr (Fact.out : p.Prime).one_le) hs), f, h3,
    fun N X => ⟨(X.isSz hS).mono (h4 N X).1 hs, (X.isSz hS).mono (h4 N X).2 hs⟩⟩

theorem log_two_mul_le_add_succ (a b : ℕ) : Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) a
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) b
  have e : (Nat.log 2 a).succ + (Nat.log 2 b).succ = Nat.log 2 a + Nat.log 2 b + 2 := by omega
  have h3 : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
    calc a * b < 2 ^ (Nat.log 2 a).succ * 2 ^ (Nat.log 2 b).succ :=
          mul_lt_mul'' h1 h2 (Nat.zero_le _) (Nat.zero_le _)
      _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by rw [← pow_add, e]
  have := Nat.log_lt_of_lt_pow (by positivity) h3
  omega

theorem linear_mul_log_le_mul_succ_mul_log (n d D : ℕ) : (n * D + d + 1) * Nat.log 2 (n * D + d + 2) ≤
    ((n + d + 1) * (Nat.log 2 (n + d + 2) + 2)) * ((D + 1) * Nat.log 2 (D + 2)) := by
  have hl : 1 ≤ Nat.log 2 (D + 2) := Nat.le_log_of_pow_le (by norm_num) (by rw [pow_one]; omega)
  have h1 : n * D + d + 2 ≤ (n + d + 2) * (D + 2) := by nlinarith
  have h2 := (Nat.log_mono_right h1).trans (log_two_mul_le_add_succ (n + d + 2) (D + 2))
  have h3 : Nat.log 2 (n * D + d + 2) ≤ (Nat.log 2 (n + d + 2) + 2) * Nat.log 2 (D + 2) := by
    nlinarith [Nat.zero_le (Nat.log 2 (n + d + 2))]
  have h4 : n * D + d + 1 ≤ (n + d + 1) * (D + 1) := by nlinarith
  calc (n * D + d + 1) * Nat.log 2 (n * D + d + 2)
      ≤ ((n + d + 1) * (D + 1)) * ((Nat.log 2 (n + d + 2) + 2) * Nat.log 2 (D + 2)) := Nat.mul_le_mul h4 h3
    _ = _ := by ring

theorem cutProperty_holds (a : S.TruncatedSeriesAuxProperty) (b : S.GeneratorAndPrimePowerElement) (c : S.TruncatedSeriesPolynomial) (e : S.JoinProperty) (h : S.TruncatedSeriesHeightBound) (t : S.SlowGrowthTailBound) : S.TruncationSmallJet := by
  intro K₀ n g l _ Φ K hF hK hfin hee p k _ io Δ d B B' hBB
  haveI : FiniteDimensional ℚ K := hfin
  haveI : NumberField K := ⟨⟩
  have hSt : Std Φ K l := ⟨hF, hK, hfin⟩
  have hpr : p.Prime := Fact.out
  have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hpr.one_le
  have hp1' : (1 : ℝ) < p := Nat.one_lt_cast.mpr hpr.one_lt
  have hpC : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) p, norm_algebraMap', Padic.norm_p]
  set jj : K →+* ℂ_[p] := io.comp (algebraMap K ℂ) with hjj
  have hu : ∀ i, jj (Δ.y i) = io (Φ.y Δ.z i) := fun i => congrArg io (Δ.eq.2.1 i)
  have hGood := Δ.pt.2.2.1.1
  have hSmallSpreadSmallDefect : ∀ i, ‖Δ.x i - io (Φ.y Δ.z i)‖ < 1 := Δ.pt.2.2.1.2.1
  have hy1 : ∀ i, ‖jj (Δ.y i)‖ ≤ 1 := fun i => by rw [hu]; exact hGood.2.1 i
  have hx1 : ∀ i, ‖Δ.x i‖ ≤ 1 := fun i => by
    have := IsUltrametricDist.norm_add_le_max (Δ.x i - io (Φ.y Δ.z i)) (io (Φ.y Δ.z i))
    rw [sub_add_cancel] at this
    exact this.trans (max_le (hSmallSpreadSmallDefect i).le (hGood.2.1 i))
  obtain ⟨Ch, hCh1, hCh2⟩ := h K₀ n g l Φ K hF hK hfin hee p k io Δ.z Δ.v Δ.pt.1 Δ.pt.2.1 hGood Δ.eq.2.2
  obtain ⟨ct, hct⟩ := t p n Ch (fun i => Δ.x i - jj (Δ.y i)) (fun i => by
    show ‖Δ.x i - jj (Δ.y i)‖ < 1
    rw [hu]; exact hSmallSpreadSmallDefect i)
  obtain ⟨m, Cs, cc, hcc, hsec⟩ := a K₀ n g l Φ K hF hK hfin hee p k io Δ d B'
  obtain ⟨_θ, _ϖ, _f, Cm, _d, _h1, _h2, _h3, _h4, _h5, _h6, hint, _h7, _h8, hmv⟩ := b K p jj
  obtain ⟨cP, hP⟩ := c K p jj (Fin n) Δ.y d B hy1
  obtain ⟨cE, hE⟩ := c K p jj Empty Empty.elim d B (fun i => i.elim)
  obtain ⟨L, hL0⟩ := pow_unbounded_of_one_lt (∑ i, ‖cc i‖) hp1'
  have hL : ∀ i, ‖cc i‖ ≤ (p : ℝ) ^ L := fun i =>
    (Finset.single_le_sum (f := fun i => ‖cc i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)).trans hL0.le
  have hPL : ((p : ℂ_[p]) ^ L) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hpr.ne_zero)
  have hpK : ((p : K) ^ L) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hpr.ne_zero)
  have hrange : io '' (K : Set ℂ) ⊆ Set.range jj := by
    rintro _ ⟨w, hw, rfl⟩; exact ⟨⟨w, hw⟩, rfl⟩
  have hxc : ∀ i, (p : ℂ_[p]) ^ L * cc i ∈ closure (Set.range jj) := fun i =>
    map_mem_closure (f := fun z => (p : ℂ_[p]) ^ L * z) (continuous_const.mul continuous_id)
      (closure_mono hrange (hcc i)) (by rintro _ ⟨y, rfl⟩; exact ⟨(p : K) ^ L * y, by simp⟩)
  have hxn : ∀ i, ‖(p : ℂ_[p]) ^ L * cc i‖ ≤ 1 := fun i => by
    rw [norm_mul, norm_pow, hpC, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]; exact hL i
  obtain ⟨A, hA⟩ : ∃ A, A = Cs * ((n + d + 1) * (Nat.log 2 (n + d + 2) + 2)) := ⟨_, rfl⟩
  obtain ⟨X1, hX1⟩ : ∃ X, X = cP * (Ch + 1) := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ : ∃ X, X = 2 * cE * Cm := ⟨_, rfl⟩
  obtain ⟨X3, hX3⟩ : ∃ X, X = 2 * cE * (p * L + Cm * (L + Cs + 1) + 1) := ⟨_, rfl⟩
  obtain ⟨C, hCA, hCs, hCX1, hChP, hCEL, hCdeg, hCX2, hC1⟩ : ∃ C : ℕ, A ≤ C ∧ Cs ≤ C ∧ X1 ≤ C ∧ Ch + cP ≤ C ∧
      L + cE ≤ C ∧ 2 * n + 2 * d + ct ≤ C ∧ X2 ≤ C ∧ 1 ≤ C :=
    ⟨A + Cs + X1 + Ch + cP + L + cE + 2 * n + 2 * d + ct + X2 + 1, by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega⟩
  refine ⟨m, C, ?_⟩
  filter_upwards [hsec, hP, hE, eventually_ge_atTop (X3 + 1)] with κ hκs hκP hκE hκ
  intro D hD
  have hsb : Cs * (n * D + d + 1) * Nat.log 2 (n * D + d + 2) ≤ κ ^ B' := by
    calc Cs * (n * D + d + 1) * Nat.log 2 (n * D + d + 2)
        = Cs * ((n * D + d + 1) * Nat.log 2 (n * D + d + 2)) := by ring
      _ ≤ Cs * (((n + d + 1) * (Nat.log 2 (n + d + 2) + 2)) * ((D + 1) * Nat.log 2 (D + 2))) :=
          Nat.mul_le_mul le_rfl (linear_mul_log_le_mul_succ_mul_log n d D)
      _ = A * ((D + 1) * Nat.log 2 (D + 2)) := by rw [hA]; ring
      _ ≤ C * ((D + 1) * Nat.log 2 (D + 2)) := Nat.mul_le_mul hCA le_rfl
      _ = C * (D + 1) * Nat.log 2 (D + 2) := by ring
      _ ≤ κ ^ B' := hD
  obtain ⟨w₁, hw₁, hS⟩ := hκs (n * D + d) hsb
  choose S T₁ hSlow hSh hT₁ using hS
  refine ⟨w₁, S, rationalSize_mono hSt hw₁ (Nat.mul_le_mul hCs le_rfl), hSlow, ?_⟩
  intro M R hM hMR j
  have hl1 : 1 ≤ Nat.log 2 (M + 2) := Nat.le_log_of_pow_le (by norm_num) (by rw [pow_one]; omega)
  obtain ⟨T₂, hcut, hBd₂⟩ := hCh2 M
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (M + 1) * Nat.log 2 (M + 2) := ⟨_, rfl⟩
  have hMY : M + 1 ≤ Y := by
    rw [hY]
    calc M + 1 = (M + 1) * 1 := (mul_one _).symm
      _ ≤ (M + 1) * Nat.log 2 (M + 2) := Nat.mul_le_mul le_rfl hl1
  have hY1 : 1 ≤ Y := by omega
  have hCY : C * Y ≤ κ ^ B := by rw [hY, ← mul_assoc]; exact hM
  have hp2 : cP * (Ch * (M + 1) * Nat.log 2 (M + 2) + 1) ≤ κ ^ B := by
    calc cP * (Ch * (M + 1) * Nat.log 2 (M + 2) + 1) = cP * (Ch * Y + 1) := by rw [hY]; ring
      _ ≤ cP * ((Ch + 1) * Y) := Nat.mul_le_mul le_rfl (by rw [add_mul, one_mul]; omega)
      _ = X1 * Y := by rw [hX1]; ring
      _ ≤ C * Y := Nat.mul_le_mul hCX1 le_rfl
      _ ≤ κ ^ B := hCY
  obtain ⟨w₂, hw₂, hF2⟩ := hκP _ T₂ _ _ hp2 hBd₂
  choose F hFlow hFsh using hF2
  choose y hyH hyN using fun i => hmv _ (hxc i) (hxn i) (R + L + Cs * κ ^ B' * κ ^ 5)
  let c' : Δ.J d → K := fun i => (y i : K) / (p : K) ^ L
  have hTE : Bd jj (p * L + Cm * (R + L + Cs * κ ^ B' * κ ^ 5 + 1)) L
      (fun i => (MvPolynomial.C (c' i) : MvPolynomial Empty K)) := by
    refine ⟨(p : 𝓞 K) ^ L, pow_ne_zero _ (Nat.cast_ne_zero.mpr hpr.ne_zero), ?_, fun i => ⟨by simp, fun β => ?_⟩⟩
    · intro σ
      have e5 : σ (((p : 𝓞 K) ^ L : 𝓞 K) : K) = (p : ℂ) ^ L := by simp
      rw [e5, norm_pow, Complex.norm_natCast]
      have h6 : p ^ L ≤ 2 ^ (p * L + Cm * (R + L + Cs * κ ^ B' * κ ^ 5 + 1)) :=
        calc p ^ L ≤ (2 ^ p) ^ L := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := p)).le L
          _ = 2 ^ (p * L) := by rw [← pow_mul]
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast h6
    · obtain rfl : β = 0 := Subsingleton.elim _ _
      rw [coeff_zero_C]
      refine ⟨?_, y i, houseBound_mono (hyH i) (by omega), ?_⟩
      · simp only [c']
        rw [map_div₀, map_pow, map_natCast, norm_div, norm_pow, hpC, inv_pow, div_inv_eq_mul]
        calc ‖jj (y i)‖ * (p : ℝ) ^ L ≤ 1 * (p : ℝ) ^ L := mul_le_mul_of_nonneg_right (hint _) (by positivity)
          _ = _ := one_mul _
      · simp only [c']
        rw [show (((p : 𝓞 K) ^ L : 𝓞 K) : K) = (p : K) ^ L by simp, mul_comm, div_mul_cancel₀ _ hpK]
  have hQ : κ ^ B' * κ ^ 5 = κ ^ (B' + 5) := (pow_add _ _ _).symm
  have hκ1 : 1 ≤ κ := by omega
  have hQ1 : 1 ≤ κ ^ (B' + 5) := Nat.one_le_pow _ _ (by omega)
  have hB6 : κ * κ ^ (B' + 5) ≤ κ ^ B := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right hκ1 (by omega)
  have hc2 : 2 * cE * (p * L + Cm * (L + Cs * κ ^ (B' + 5) + 1) + 1) ≤ κ ^ B := by
    obtain ⟨q, hq⟩ : ∃ q, κ ^ (B' + 5) = q + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hQ1).symm⟩
    have h1 : p * L + Cm * (L + Cs * κ ^ (B' + 5) + 1) + 1 ≤ (p * L + Cm * (L + Cs + 1) + 1) * κ ^ (B' + 5) := by
      rw [hq]; ring_nf; omega
    calc 2 * cE * (p * L + Cm * (L + Cs * κ ^ (B' + 5) + 1) + 1)
        ≤ 2 * cE * ((p * L + Cm * (L + Cs + 1) + 1) * κ ^ (B' + 5)) := Nat.mul_le_mul le_rfl h1
      _ = X3 * κ ^ (B' + 5) := by rw [hX3]; ring
      _ ≤ κ * κ ^ (B' + 5) := Nat.mul_le_mul (by omega) le_rfl
      _ ≤ κ ^ B := hB6
  have hRM : C * R ≤ M := by
    have e0 : C * (D + R + 1) = C * D + C * R + C := by ring
    omega
  have hc1 : 2 * cE * Cm * R ≤ κ ^ B := by
    calc 2 * cE * Cm * R = X2 * R := by rw [hX2]
      _ ≤ C * R := Nat.mul_le_mul hCX2 le_rfl
      _ ≤ M := hRM
      _ ≤ Y := by omega
      _ ≤ C * Y := le_mul_of_one_le_left (Nat.zero_le _) hC1
      _ ≤ κ ^ B := hCY
  have hpE : cE * (p * L + Cm * (R + L + Cs * κ ^ B' * κ ^ 5 + 1) + 1) ≤ κ ^ B := by
    have e1 : cE * (p * L + Cm * (R + L + Cs * κ ^ B' * κ ^ 5 + 1) + 1) * 2 =
        2 * cE * Cm * R + 2 * cE * (p * L + Cm * (L + Cs * κ ^ (B' + 5) + 1) + 1) := by rw [← hQ]; ring
    omega
  obtain ⟨w₃, hw₃, hG⟩ := hκE (Δ.J d) (fun i => (MvPolynomial.C (c' i) : MvPolynomial Empty K)) _ L hpE hTE
  choose G hGlow hGsh using hG
  have hL2 : Ch * Nat.log 2 (M + 2) + cP ≤ C * Nat.log 2 (M + 2) := by
    have h7 := Nat.mul_le_mul hChP (le_refl (Nat.log 2 (M + 2)))
    have h8 : cP ≤ cP * Nat.log 2 (M + 2) := le_mul_of_one_le_right (Nat.zero_le _) hl1
    rw [add_mul] at h7
    omega
  refine ⟨w₂, w₃, F, G, heightBound_mono_size_level hw₂ (Nat.mul_le_mul (by omega) le_rfl) hL2,
    heightBound_mono_size_level hw₃ (Nat.mul_le_mul (by omega) le_rfl) (by omega), fun i => ⟨hGlow i, c' i, hGsh i⟩,
    fun s => ⟨hFlow s, ⟨T₂ s, hcut s, hFsh s⟩, ?_⟩⟩
  intro V ι₀ ι₁ ι₂ ι₃ tt W hinj hctr
  have hH1 : (1 : ℝ) ≤ (p : ℝ) ^ (Cs * κ ^ B') := one_le_pow₀ hp1
  refine e K p jj V (Fin m) _ _ (Δ.J d) n d D (κ ^ 5) Δ.i₀ Δ.x Δ.y w₁ w₂ w₃ ι₀ ι₁ ι₂ ι₃ tt W (S s) (F s) G cc c'
    (T₁ s) (T₂ s) (((p : ℝ) ^ R)⁻¹) ((p : ℝ) ^ (Cs * κ ^ B')) hctr (hSh s) (hFsh s) hGsh hinj hH1 (by positivity) hx1
    ?_ ?_ ?_
  · obtain ⟨u, -, hu'⟩ := hw₁
    exact fun a β => (hu' a β).2.1
  · intro i
    refine ⟨(hSlow s i).1, ?_⟩
    have e1 : jj (c' i) - cc i = (jj (y i) - (p : ℂ_[p]) ^ L * cc i) / (p : ℂ_[p]) ^ L := by
      simp only [c', map_div₀, map_pow, map_natCast]
      rw [sub_div, mul_div_cancel_left₀ _ hPL]
    rw [e1, norm_div, norm_pow, hpC, inv_pow, div_inv_eq_mul, ← pow_mul]
    calc ‖jj (y i) - (p : ℂ_[p]) ^ L * cc i‖ * (p : ℝ) ^ L * (p : ℝ) ^ (Cs * κ ^ B' * κ ^ 5)
        ≤ ((p : ℝ) ^ (R + L + Cs * κ ^ B' * κ ^ 5))⁻¹ * (p : ℝ) ^ L * (p : ℝ) ^ (Cs * κ ^ B' * κ ^ 5) := by
          gcongr; exact hyN i
      _ = ((p : ℝ) ^ R)⁻¹ := by rw [pow_add, pow_add]; field_simp
  · intro β hβ
    have hdeg : 2 * β.degree + ct * (R + 1) ≤ M := by
      have e2 : (2 * n + 2 * d + ct) * (D + R + 1) = 2 * (n * D) + 2 * (n * R) + 2 * n + 2 * (d * D) + 2 * (d * R) +
          2 * d + ct * D + ct * R + ct := by ring
      have e3 : ct * (R + 1) = ct * R + ct := by ring
      have e4 := Nat.mul_le_mul hCdeg (le_refl (D + R + 1))
      omega
    have hT := hct (MvPowerSeries.map io (Φ.ser Δ.z (fl Φ Δ.v s))) (map jj (T₂ s)) M R β
      (fun γ => by rw [MvPowerSeries.coeff_map]; exact hCh1 s γ)
      (fun γ => by
        rw [coeff_map, MvPowerSeries.coeff_map]
        show io (((T₂ s).coeff γ : K) : ℂ) = _
        rw [hcut s γ, apply_ite io, map_zero]) hdeg
    rw [coeff_sub, hT₁ s β hβ]
    simpa only [MvPowerSeries.coeff_map, hu] using hT

end MumfordTateTateForms.LU.S
