import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.ComplexEstimates.InterpolationBound
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSeries.Holomorphy
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.AuxiliaryFunction.SiegelPigeonhole

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem exists_signs {ι : Type} [Fintype ι] {r : ℕ} (v : Fin r → ι → ℂ) {M η : ℝ} (hη : 0 < η)
    (hM : 0 ≤ M) (h : ∀ i a, ‖v i a‖ ≤ M) (k : (3 + 4 * r * M / η) ^ (2 * Fintype.card ι) < 2 ^ r) :
    ∃ e : Fin r → ℤ, e ≠ 0 ∧ (∀ i, |e i| ≤ 1) ∧ ∀ a, ‖∑ i, e i * v i a‖ ≤ η :=
  exists_small_signed_sum_pigeonhole v hη hM h k

set_option maxHeartbeats 1600000 in
theorem siegel (g a : ℕ) : ∃ C : ℕ, ∀ (Q : ℝ) (r : ℕ) (κ : Type) [Fintype κ]
    (f : Fin r → κ → Mat ℂ g → ℂ), C ≤ Q → Q ^ C ≤ r → r ≤ Real.exp Q → Fintype.card κ ≤ Q ^ a →
    (∀ i c Ω, Reg (2 * Q ^ a) Ω → ‖f i c Ω‖ ≤ Real.exp (Q ^ a) ∧
      DifferentiableAt ℂ (fun M : Fin g → Fin g → ℂ => f i c (of M)) (of.symm Ω)) →
    ∃ e : Fin r → ℤ, e ≠ 0 ∧ (∀ i, |e i| ≤ 1) ∧ ∀ c Ω, Reg (Q ^ a) Ω → nm Ω ≤ Q ^ a →
      ‖∑ i, e i * f i c Ω‖ ≤ Real.exp (-Q ^ a) := by
  classical
  obtain ⟨A, hA1, hA⟩ := node_bound (Fin g × Fin g)
  set α : ℕ := ⌈A⌉₊ with hα
  have hAα : A ≤ α := Nat.le_ceil A
  have hα1 : 1 ≤ α := by exact_mod_cast hA1.trans hAα
  set R : ℕ := 8 * α + 4 with hR
  set c0 : ℕ := 4 * R * (2 * g * g + 1) + 3 * α + 10 with hc0
  set E : ℕ := 3 * (g * g) + 2 with hE
  set Dg : ℕ := (2 * a + 2) * E with hDg
  set B : ℕ := 2 * c0 ^ E with hB
  refine ⟨Dg + B * 2 ^ Dg + 1, ?_⟩
  clear_value B Dg E c0 R α
  intro Q r κ _ f hCQ hQr hrQ hκ hf
  have hCQ' : ((Dg + B * 2 ^ Dg + 1 : ℕ) : ℝ) ≤ Q := hCQ
  push_cast at hCQ'
  have hQ1 : 1 ≤ Q := by
    have : (0 : ℝ) ≤ Dg + B * 2 ^ Dg := by positivity
    linarith
  set q : ℕ := ⌈Q⌉₊ with hqdef
  have hq : Q ≤ q := Nat.le_ceil Q
  have hq2 : (q : ℝ) < Q + 1 := Nat.ceil_lt_add_one (by linarith)
  have hq1 : 1 ≤ q := by exact_mod_cast hQ1.trans hq
  set h : ℕ := q ^ a with hhdef
  have hQa : Q ^ a ≤ h := by
    rw [hhdef]; push_cast; exact pow_le_pow_left₀ (by linarith) hq a
  have hQa1 : 1 ≤ Q ^ a := one_le_pow₀ hQ1
  set W : ℕ := 2 * g * g * h + 1 with hW
  set D : ℕ := 2 * R * W with hD
  set N : ℕ := h * D with hN
  set L : ℕ := 2 * h + q with hL
  set P : ℕ := 4 + 2 * q + α * L + 4 * h with hP
  clear_value P L N D W h q
  have hR0 : (0 : ℝ) < R := by rw [hR]; positivity
  have hW0 : (0 : ℝ) < W := by rw [hW]; positivity
  set t : ℝ := 1 / (R * W) with htdef
  have ht0 : 0 < t := by positivity
  have htR : t * R = 1 / W := by rw [htdef]; field_simp
  have hD2 : (2 : ℝ) / D = t := by
    rw [htdef, hD]; push_cast; field_simp
  have hD0 : (0 : ℝ) < D := by rw [hD]; push_cast; positivity
  let key : Mat ℂ g → Fin g × Fin g → ℤ × ℤ := fun Ω p =>
    (⌊(Ω p.1 p.2).re * D⌋, ⌊(Ω p.1 p.2).im * D⌋)
  set K : Finset (Fin g × Fin g → ℤ × ℤ) :=
    Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N with hK
  let met : (Fin g × Fin g → ℤ × ℤ) → Prop := fun k =>
    ∃ Ω : Mat ℂ g, Reg (Q ^ a) Ω ∧ nm Ω ≤ Q ^ a ∧ key Ω = k
  let pt : Mat ℂ g → (Fin g × Fin g → ℂ) → Mat ℂ g := fun Ω₀ z =>
    of fun i j => Ω₀ i j + (t : ℂ) * z (i, j)
  let node : (Fin g × Fin g → Fin L) → Fin g × Fin g → ℂ := fun l p => ((l p : ℕ) : ℂ) / L
  have hreg : ∀ Ω₀, Reg (Q ^ a) Ω₀ → ∀ z : Fin g × Fin g → ℂ, ‖z‖ ≤ R → Reg (2 * Q ^ a) (pt Ω₀ z) := by
    intro Ω₀ hΩ z hz
    apply Reg.near (by positivity) hΩ
    have hnm : nm (pt Ω₀ z - Ω₀) ≤ g * g * (t * R) := by
      unfold nm
      calc ∑ i, ∑ j, ‖(pt Ω₀ z - Ω₀) i j‖ ≤ ∑ i : Fin g, ∑ j : Fin g, t * R := by
            gcongr with i _ j _
            have e : (pt Ω₀ z - Ω₀) i j = (t : ℂ) * z (i, j) := by
              simp [pt]
            rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
            exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm z (i, j)).trans hz) ht0.le
        _ = g * g * (t * R) := by simp [Finset.sum_const]; ring
    rw [htR] at hnm
    have hWe : (W : ℝ) = 2 * g * g * h + 1 := by rw [hW]; push_cast; ring
    have h1 : 2 * Q ^ a * (g * g) ≤ 2 * h * (g * g) := by
      have : (0 : ℝ) ≤ g * g := by positivity
      nlinarith
    calc 2 * Q ^ a * nm (pt Ω₀ z - Ω₀) ≤ 2 * Q ^ a * (g * g * (1 / W)) := by gcongr
      _ = 2 * Q ^ a * (g * g) / W := by ring
      _ ≤ 1 := by rw [div_le_one hW0, hWe]; linarith
  have hdiff : ∀ Ω₀, Reg (Q ^ a) Ω₀ → ∀ i c (z : Fin g × Fin g → ℂ), ‖z‖ ≤ R →
      DifferentiableAt ℂ (fun z => f i c (pt Ω₀ z)) z := by
    intro Ω₀ hΩ i c z hz
    have h1 := (hf i c (pt Ω₀ z) (hreg Ω₀ hΩ z hz)).2
    have h2 : DifferentiableAt ℂ (fun z : Fin g × Fin g → ℂ => fun i j => Ω₀ i j + (t : ℂ) * z (i, j)) z := by
      rw [differentiableAt_pi]; intro i
      rw [differentiableAt_pi]; intro j
      exact (differentiableAt_const _).add ((differentiableAt_apply (i, j) z).const_mul _)
    exact DifferentiableAt.comp (g := fun M : Fin g → Fin g → ℂ => f i c (of M))
      (f := fun z : Fin g × Fin g → ℂ => fun i j => Ω₀ i j + (t : ℂ) * z (i, j)) z (by exact h1) h2
  have hnode : ∀ l, ‖node l‖ ≤ 1 := by
    intro l
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun p => ?_
    have hL0 : (0 : ℝ) < L := by rw [hL]; push_cast; positivity
    simp only [node, norm_div, Complex.norm_natCast]
    rw [div_le_one hL0]
    exact_mod_cast (l p).2.le
  have hR1 : (1 : ℝ) ≤ R := by rw [hR]; push_cast; linarith
  let v : Fin r → (↥K × κ × (Fin g × Fin g → Fin L)) → ℂ := fun i x =>
    if hm : met x.1.1 then f i x.2.1 (pt (Classical.choose hm) (node x.2.2)) else 0
  have hv : ∀ i x, ‖v i x‖ ≤ Real.exp (Q ^ a) := by
    intro i x
    by_cases hm : met x.1.1
    · have e : v i x = f i x.2.1 (pt (Classical.choose hm) (node x.2.2)) := dif_pos hm
      rw [e]
      exact (hf i _ _ (hreg _ (Classical.choose_spec hm).1 _ ((hnode _).trans hR1))).1
    · have e : v i x = 0 := dif_neg hm
      rw [e, norm_zero]; positivity
  set η : ℝ := Real.exp (-Q ^ a) / (2 * A ^ L) with hη
  have hAL0 : 0 < A ^ L := by positivity
  have hη0 : 0 < η := by positivity
  have hk : (3 + 4 * r * Real.exp (Q ^ a) / η) ^ (2 * Fintype.card (↥K × κ × (Fin g × Fin g → Fin L)))
      < 2 ^ r := by
    have hexp1 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith
    have hr : (r : ℝ) ≤ 2 ^ (2 * q) := by
      calc (r : ℝ) ≤ Real.exp Q := hrQ
        _ ≤ Real.exp q := Real.exp_le_exp.2 hq
        _ = Real.exp 1 ^ q := (Real.exp_one_pow q).symm
        _ ≤ 4 ^ q := pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 q
        _ = 2 ^ (2 * q) := by rw [pow_mul]; norm_num
    have hAL : A ^ L ≤ 2 ^ (α * L) := by
      calc A ^ L ≤ (α : ℝ) ^ L := pow_le_pow_left₀ (by linarith) hAα L
        _ ≤ ((2 : ℝ) ^ α) ^ L :=
            pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.lt_two_pow_self.le) L
        _ = 2 ^ (α * L) := by rw [← pow_mul]
    have hEx : Real.exp (Q ^ a) ^ 2 ≤ 2 ^ (4 * h) := by
      calc Real.exp (Q ^ a) ^ 2 ≤ Real.exp h ^ 2 := by gcongr
        _ = (Real.exp 1 ^ h) ^ 2 := by rw [Real.exp_one_pow]
        _ ≤ ((4 : ℝ) ^ h) ^ 2 := by gcongr
        _ = 2 ^ (4 * h) := by
            rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
    have hX : 4 * r * Real.exp (Q ^ a) / η = 8 * (r * A ^ L * Real.exp (Q ^ a) ^ 2) := by
      rw [hη, Real.exp_neg]; field_simp; ring
    have hPb : 3 + 4 * r * Real.exp (Q ^ a) / η ≤ 2 ^ P := by
      rw [hX]
      have h3 := mul_le_mul (mul_le_mul hr hAL (by positivity) (by positivity)) hEx
        (by positivity) (by positivity)
      have hY : (1 : ℝ) ≤ 2 ^ (2 * q) * 2 ^ (α * L) * 2 ^ (4 * h) := by
        rw [← pow_add, ← pow_add]; exact one_le_pow₀ (by norm_num)
      have : (2 : ℝ) ^ P = 16 * (2 ^ (2 * q) * 2 ^ (α * L) * 2 ^ (4 * h)) := by
        rw [hP, pow_add, pow_add, pow_add]; norm_num; ring
      rw [this]; linarith
    set m := Fintype.card (↥K × κ × (Fin g × Fin g → Fin L)) with hm
    have hcard : m = K.card * Fintype.card κ * L ^ (g * g) := by
      rw [hm]; simp [mul_assoc]
    have hKc : K.card = ((2 * N + 1) * (2 * N + 1)) ^ (g * g) := by
      rw [hK]
      simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_product, Int.card_Icc,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      have : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
      rw [this]
    have hκ' : Fintype.card κ ≤ h := by exact_mod_cast hκ.trans hQa
    set u : ℕ := q ^ (a + 1) with hu
    have hu1 : 1 ≤ u := by rw [hu]; exact Nat.one_le_pow _ _ hq1
    have hhu : h ≤ u := by rw [hhdef, hu]; exact Nat.pow_le_pow_right hq1 (by omega)
    have hqu : q ≤ u := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ u := by rw [hu]; exact Nat.pow_le_pow_right hq1 (by omega)
    have huu : u ≤ u * u := Nat.le_mul_of_pos_left u hu1
    have hc0p : 0 < c0 := by rw [hc0]; linarith [Nat.zero_le (4 * R * (2 * g * g + 1))]
    set Z : ℕ := c0 * (u * u) with hZ
    have hZu : u * u ≤ Z := Nat.le_mul_of_pos_left _ hc0p
    have hNZ : 2 * N + 1 ≤ Z := by
      calc 2 * N + 1 = 2 * (h * (2 * R * (2 * g * g * h + 1))) + 1 := by rw [hN, hD, hW]
        _ ≤ 2 * (u * (2 * R * (2 * g * g * u + u))) + u * u := by gcongr; exact Nat.one_le_iff_ne_zero.2 (by positivity)
        _ = (4 * R * (2 * g * g + 1) + 1) * (u * u) := by ring
        _ ≤ Z := Nat.mul_le_mul_right _ (by rw [hc0]; linarith [Nat.zero_le (4 * R * (2 * g * g + 1))])
    have hhZ : h ≤ Z := hhu.trans (huu.trans hZu)
    have hκZ : Fintype.card κ ≤ Z := hκ'.trans hhZ
    have hL3 : L ≤ 3 * (u * u) := by rw [hL]; linarith [hhu.trans huu, hqu.trans huu]
    have hLZ : L ≤ Z := hL3.trans (Nat.mul_le_mul_right _ (by rw [hc0]; linarith [Nat.zero_le (4 * R * (2 * g * g + 1))]))
    have hPZ : P ≤ Z := by
      have h1 : α * L ≤ α * (3 * (u * u)) := Nat.mul_le_mul_left α hL3
      have h2 : P ≤ (10 + 3 * α) * (u * u) := by
        have hq' := hqu.trans huu
        have hh' := hhu.trans huu
        have h1' := hu1.trans huu
        rw [hP]; linarith
      exact h2.trans (Nat.mul_le_mul_right _ (by rw [hc0]; linarith [Nat.zero_le (4 * R * (2 * g * g + 1))]))
    have hΦ : P * (2 * m) ≤ B * q ^ Dg := by
      rw [hcard, hKc]
      calc P * (2 * (((2 * N + 1) * (2 * N + 1)) ^ (g * g) * Fintype.card κ * L ^ (g * g)))
          ≤ Z * (2 * ((Z * Z) ^ (g * g) * Z * Z ^ (g * g))) := by gcongr
        _ = 2 * Z ^ E := by rw [hE]; ring
        _ = B * q ^ Dg := by rw [hB, hDg, hZ, hu]; ring
    have hqQ : (q : ℝ) ≤ 2 * Q := by linarith
    have hQ0 : 0 < Q := by linarith
    have hlast : ((B * q ^ Dg : ℕ) : ℝ) < r := by
      push_cast
      have hQD : 0 < Q ^ Dg := pow_pos hQ0 _
      calc (B : ℝ) * q ^ Dg ≤ B * (2 * Q) ^ Dg :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hqQ Dg) (by positivity)
        _ = (B * 2 ^ Dg) * Q ^ Dg := by rw [mul_pow]; ring
        _ < Q * Q ^ Dg := by
            have : (B : ℝ) * 2 ^ Dg < Q := by linarith
            exact mul_lt_mul_of_pos_right this hQD
        _ ≤ Q ^ (Dg + B * 2 ^ Dg + 1) := by
            have h1 : (1 : ℝ) ≤ Q ^ (B * 2 ^ Dg) := one_le_pow₀ hQ1
            rw [pow_add, pow_add, pow_one]
            calc Q * Q ^ Dg = Q ^ Dg * 1 * Q := by ring
              _ ≤ Q ^ Dg * Q ^ (B * 2 ^ Dg) * Q :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hQD.le) hQ0.le
        _ ≤ r := hQr
    have hlt : P * (2 * m) < r := by
      have h5 : ((P * (2 * m) : ℕ) : ℝ) < r := lt_of_le_of_lt (by exact_mod_cast hΦ) hlast
      exact_mod_cast h5
    calc (3 + 4 * r * Real.exp (Q ^ a) / η) ^ (2 * m) ≤ ((2 : ℝ) ^ P) ^ (2 * m) := by
          gcongr
      _ = 2 ^ (P * (2 * m)) := by rw [← pow_mul]
      _ < 2 ^ r := pow_lt_pow_right₀ (by norm_num) hlt
  obtain ⟨e, he0, he1, hsmall⟩ := exists_signs v hη0 (Real.exp_pos _).le hv hk
  refine ⟨e, he0, he1, ?_⟩
  intro c Ω hΩ hnmΩ
  have hkK : key Ω ∈ K := by
    rw [hK, Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_product]
    have hle : ‖Ω p.1 p.2‖ ≤ Q ^ a := by
      refine le_trans ?_ hnmΩ
      unfold nm
      calc ‖Ω p.1 p.2‖ ≤ ∑ j, ‖Ω p.1 j‖ :=
            Finset.single_le_sum (f := fun j => ‖Ω p.1 j‖) (fun j _ => norm_nonneg _)
              (Finset.mem_univ p.2)
        _ ≤ ∑ i, ∑ j, ‖Ω i j‖ :=
            Finset.single_le_sum (f := fun i => ∑ j, ‖Ω i j‖)
              (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ p.1)
    have hND : (N : ℝ) = h * D := by rw [hN]; push_cast; ring
    have hb : ∀ x : ℝ, |x| ≤ Q ^ a → ⌊x * D⌋ ∈ Finset.Icc (-(N : ℤ)) N := by
      intro x hx
      have h1 : |x| * D ≤ h * D := mul_le_mul_of_nonneg_right (hx.trans hQa) hD0.le
      have h2 := neg_abs_le x
      have h3 := le_abs_self x
      have h4 := mul_nonneg (by linarith : 0 ≤ x + |x|) hD0.le
      have h5 := mul_le_mul_of_nonneg_right h3 hD0.le
      rw [Finset.mem_Icc]
      constructor
      · rw [Int.le_floor]; push_cast; nlinarith
      · rw [Int.floor_le_iff]; push_cast; nlinarith
    exact ⟨hb _ ((Complex.abs_re_le_norm _).trans hle), hb _ ((Complex.abs_im_le_norm _).trans hle)⟩
  have hm : met (key Ω) := ⟨Ω, hΩ, hnmΩ, rfl⟩
  obtain ⟨hΩ₀, -, hkey⟩ := Classical.choose_spec hm
  set Ω₀ := Classical.choose hm with hΩ₀def
  have hv' : ∀ i l, v i (⟨key Ω, hkK⟩, c, l) = f i c (pt Ω₀ (node l)) := fun i l => dif_pos hm
  let F : (Fin g × Fin g → ℂ) → ℂ := fun z => ∑ i, (e i : ℂ) * f i c (pt Ω₀ z)
  have hFd : ∀ z : Fin g × Fin g → ℂ, ‖z‖ ≤ R →
      DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ r * Real.exp (Q ^ a) := by
    intro z hz
    constructor
    · exact DifferentiableAt.fun_sum fun i _ => (hdiff Ω₀ hΩ₀ i c z hz).const_mul _
    · calc ‖F z‖ ≤ ∑ i, ‖(e i : ℂ) * f i c (pt Ω₀ z)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin r, Real.exp (Q ^ a) := by
          gcongr with i
          rw [norm_mul]
          have he : ‖(e i : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]; exact_mod_cast he1 i
          calc ‖(e i : ℂ)‖ * ‖f i c (pt Ω₀ z)‖ ≤ 1 * Real.exp (Q ^ a) :=
                mul_le_mul he (hf i c _ (hreg Ω₀ hΩ₀ z hz)).1 (norm_nonneg _) zero_le_one
            _ = Real.exp (Q ^ a) := one_mul _
        _ = r * Real.exp (Q ^ a) := by simp
  have hnodes : ∀ l : Fin g × Fin g → Fin L, ‖F fun p => ((l p : ℕ) : ℂ) / L‖ ≤ η := by
    intro l
    have := hsmall (⟨key Ω, hkK⟩, c, l)
    simp only [hv'] at this
    exact this
  have hL1 : 1 ≤ L := by rw [hL]; omega
  have hR4 : (4 : ℝ) ≤ R := by rw [hR]; push_cast; linarith
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  set z₀ : Fin g × Fin g → ℂ := fun p => (Ω p.1 p.2 - Ω₀ p.1 p.2) / t with hz₀
  have hz₀1 : ‖z₀‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun p => ?_
    have hk := congrFun hkey p
    simp only [key, Prod.mk.injEq] at hk
    have hre := Int.abs_sub_lt_one_of_floor_eq_floor hk.1
    have him := Int.abs_sub_lt_one_of_floor_eq_floor hk.2
    rw [← sub_mul, abs_mul, abs_of_pos hD0] at hre him
    have hre' : |(Ω p.1 p.2).re - (Ω₀ p.1 p.2).re| < 1 / D := by
      rw [abs_sub_comm, lt_div_iff₀ hD0]; exact hre
    have him' : |(Ω p.1 p.2).im - (Ω₀ p.1 p.2).im| < 1 / D := by
      rw [abs_sub_comm, lt_div_iff₀ hD0]; exact him
    have hnorm : ‖Ω p.1 p.2 - Ω₀ p.1 p.2‖ ≤ t := by
      calc _ ≤ |(Ω p.1 p.2 - Ω₀ p.1 p.2).re| + |(Ω p.1 p.2 - Ω₀ p.1 p.2).im| :=
            Complex.norm_le_abs_re_add_abs_im _
        _ ≤ 2 / D := by
            simp only [Complex.sub_re, Complex.sub_im]
            have : (2 : ℝ) / D = 1 / D + 1 / D := by ring
            rw [this]; linarith
        _ = t := hD2
    simp only [hz₀]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, div_le_one ht0]
    exact hnorm
  have hpt : pt Ω₀ z₀ = Ω := by
    ext i j
    simp only [pt, hz₀, Matrix.of_apply]
    field_simp
    ring
  have hmain := hA F L (R : ℝ) (r * Real.exp (Q ^ a)) η hL1 hR4 hFd hnodes z₀ hz₀1
  have hFz : F z₀ = ∑ i, (e i : ℂ) * f i c Ω := by simp only [F, hpt]
  rw [hFz] at hmain
  refine hmain.trans ?_
  have he2 : Real.exp 2 ≤ 8 := by
    have := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]; nlinarith [Real.exp_pos 1]
  have hARl : A / R ≤ Real.exp (-2) := by
    rw [div_le_iff₀ hR0, Real.exp_neg]
    have h8 := mul_le_mul_of_nonneg_right he2 (by linarith : (0 : ℝ) ≤ A)
    have : Real.exp 2 * A ≤ R := by rw [hR]; push_cast; linarith
    rw [inv_mul_eq_div, le_div_iff₀ (Real.exp_pos 2)]; linarith
  have hpow : A ^ L * (r * Real.exp (Q ^ a) / R ^ L) ≤ Real.exp (Q + Q ^ a - 2 * L) := by
    have h1 : A ^ L / R ^ L ≤ Real.exp (-2 * L) := by
      rw [← div_pow]
      calc (A / R) ^ L ≤ Real.exp (-2) ^ L :=
            pow_le_pow_left₀ (div_nonneg (by linarith) hR0.le) hARl L
        _ = Real.exp (-2 * L) := by rw [← Real.exp_nat_mul]; congr 1; ring
    calc A ^ L * (r * Real.exp (Q ^ a) / R ^ L) = (A ^ L / R ^ L) * (r * Real.exp (Q ^ a)) := by ring
      _ ≤ Real.exp (-2 * L) * (Real.exp Q * Real.exp (Q ^ a)) := by gcongr
      _ = Real.exp (Q + Q ^ a - 2 * L) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hLr : (L : ℝ) = 2 * h + q := by rw [hL]; push_cast; ring
  have h2e : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  have hexp : Real.exp (Q + Q ^ a - 2 * L) ≤ Real.exp (-Q ^ a) / 2 := by
    have hneg : Q + Q ^ a - 2 * L ≤ -Q ^ a - 1 := by rw [hLr]; linarith
    calc Real.exp (Q + Q ^ a - 2 * L) ≤ Real.exp (-Q ^ a - 1) := Real.exp_le_exp.2 hneg
      _ = Real.exp (-Q ^ a) * Real.exp (-1) := by rw [← Real.exp_add]; congr 1
      _ ≤ Real.exp (-Q ^ a) * (1 / 2) := by
          gcongr
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) h2e
      _ = Real.exp (-Q ^ a) / 2 := by ring
  have hη' : A ^ L * η = Real.exp (-Q ^ a) / 2 := by rw [hη]; field_simp
  calc A ^ L * (η + r * Real.exp (Q ^ a) / R ^ L)
      = A ^ L * η + A ^ L * (r * Real.exp (Q ^ a) / R ^ L) := by ring
    _ ≤ Real.exp (-Q ^ a) / 2 + Real.exp (-Q ^ a) / 2 := by rw [hη']; linarith [hpow, hexp]
    _ = Real.exp (-Q ^ a) := by ring

end MumfordTateTateForms
