import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.Statements.LatticeDistributions

namespace AbsoluteGrothendieck.SecondMomentDistributions.D
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem d_exists_prim : ∃ ζ : ℂ_[p], IsPrimitiveRoot ζ p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic p ℂ_[p])
    (Polynomial.degree_cyclotomic_pos p ℂ_[p] hp).ne'
  exact ⟨z, (Polynomial.isRoot_cyclotomic_iff_charZero hp).1 hz⟩

theorem d_units_root (u : ℂ_[p]ˣ) (n : ℤ) (hn : n ≠ 0) : ∃ v : ℂ_[p]ˣ, v ^ n = u := by
  have hm : 0 < n.natAbs := Int.natAbs_pos.2 hn
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : ℂ_[p]) hm
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact u.ne_zero (by simpa [zero_pow hm.ne'] using hz.symm)
  rcases Int.natAbs_eq n with h | h
  · refine ⟨Units.mk0 z hz0, ?_⟩
    rw [h, zpow_natCast]; ext; simp [hz]
  · refine ⟨(Units.mk0 z hz0)⁻¹, ?_⟩
    rw [h, zpow_neg, zpow_natCast, inv_pow, inv_inv]; ext; simp [hz]

noncomputable instance d_divUnits : DivisibleBy (Additive ℂ_[p]ˣ) ℤ :=
  divisibleByOfSMulRightSurj (Additive ℂ_[p]ˣ) ℤ fun {n} hn a => by
    obtain ⟨v, hv⟩ := d_units_root (Additive.toMul a) n hn
    exact ⟨Additive.ofMul v, by simpa [← ofMul_zpow] using congrArg Additive.ofMul hv⟩

def normLePrimeAddSubgroup : AddSubgroup ℚ_[p] where
  carrier := {x | ‖x‖ ≤ p}
  add_mem' {a b} ha hb := (Padic.nonarchimedean a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {x} hx := by simpa using hx

theorem d_norm_p_mul_le (x : ℚ_[p]) (hx : ‖x‖ ≤ p) : ‖(p : ℚ_[p]) * x‖ ≤ 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [norm_mul, Padic.norm_p, inv_mul_le_iff₀ hp, mul_one]
  exact hx

def padicIntOfNormLeOne₃ (x : ℚ_[p]) (h : ‖x‖ ≤ 1) : ℤ_[p] := ⟨x, h⟩

@[simp] theorem coe_padicIntOfNormLeOne (x : ℚ_[p]) (h : ‖x‖ ≤ 1) : ((padicIntOfNormLeOne₃ x h : ℤ_[p]) : ℚ_[p]) = x := rfl

def mulPToPadicInt : (normLePrimeAddSubgroup (p := p)) →+ ℤ_[p] where
  toFun x := padicIntOfNormLeOne₃ ((p : ℚ_[p]) * x) (d_norm_p_mul_le _ x.2)
  map_zero' := PadicInt.ext (by simp)
  map_add' x y := PadicInt.ext (by simp [mul_add])

theorem d_pow_p_units (ζ : ℂ_[p]) (hζ : IsPrimitiveRoot ζ p) :
    (Units.mk0 ζ (hζ.ne_zero (Fact.out : p.Prime).ne_zero)) ^ p = 1 := by
  ext; simp [hζ.pow_eq_one]

def zmodToRootsOfUnity (ζ : ℂ_[p]) (hζ : IsPrimitiveRoot ζ p) : ZMod p →+ Additive ℂ_[p]ˣ :=
  ZMod.lift p ⟨zmultiplesHom (Additive ℂ_[p]ˣ)
      (Additive.ofMul (Units.mk0 ζ (hζ.ne_zero (Fact.out : p.Prime).ne_zero))), by
    simp only [zmultiplesHom_apply, natCast_zsmul]
    rw [← ofMul_pow, d_pow_p_units ζ hζ]; rfl⟩

theorem d_F_val (ζ : ℂ_[p]) (hζ : IsPrimitiveRoot ζ p) (c : ZMod p) :
    ((Additive.toMul (zmodToRootsOfUnity ζ hζ c) : ℂ_[p]ˣ) : ℂ_[p]) = ζ ^ c.val := by
  have hc : c = ((c.val : ℤ) : ZMod p) := by simp
  conv_lhs => rw [hc, zmodToRootsOfUnity, ZMod.lift_coe]
  simp only [zmultiplesHom_apply, toMul_zsmul, toMul_ofMul, zpow_natCast]
  simp

theorem d_F_eq_one (ζ : ℂ_[p]) (hζ : IsPrimitiveRoot ζ p) (c : ZMod p) :
    ((Additive.toMul (zmodToRootsOfUnity ζ hζ c) : ℂ_[p]ˣ) : ℂ_[p]) = 1 ↔ c = 0 := by
  rw [d_F_val, hζ.pow_eq_one_iff_dvd]
  constructor
  · intro h
    have hlt := ZMod.val_lt c
    rw [← ZMod.val_eq_zero]
    exact Nat.eq_zero_of_dvd_of_lt h hlt
  · rintro rfl; simp

theorem d_exists_e : ∃ e : ℚ_[p] → ℂ_[p], IsAddCharWithIntegerKernel p e := by
  obtain ⟨ζ, hζ⟩ := d_exists_prim (p := p)
  have hB := Module.Baer.of_divisible (Additive ℂ_[p]ˣ)
  obtain ⟨G, hG⟩ := Module.Baer.extension_property_addMonoidHom hB (normLePrimeAddSubgroup (p := p)).subtype
    Subtype.val_injective ((zmodToRootsOfUnity ζ hζ).comp (PadicInt.toZMod.toAddMonoidHom.comp mulPToPadicInt))
  have hGM : ∀ (x : ℚ_[p]) (hx : ‖x‖ ≤ p), G x = zmodToRootsOfUnity ζ hζ
      (PadicInt.toZMod (padicIntOfNormLeOne₃ ((p : ℚ_[p]) * x) (d_norm_p_mul_le x hx))) := by
    intro x hx
    have := DFunLike.congr_fun hG ⟨x, hx⟩
    simpa [mulPToPadicInt] using this
  let e : ℚ_[p] → ℂ_[p] := fun x => ((Additive.toMul (G x) : ℂ_[p]ˣ) : ℂ_[p])
  have hmul : ∀ x y, e (x + y) = e x * e y := by
    intro x y; simp [e, map_add, toMul_add]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpow : ∀ (n : ℕ) (x : ℚ_[p]), e ((n : ℚ_[p]) * x) = e x ^ n := by
    intro n x
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, pow_zero, e]
      simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hmul, ih, pow_succ]
  refine ⟨e, hmul, fun x => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · by_contra hx
    push Not at hx
    have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
    have hv := Padic.norm_eq_zpow_neg_valuation hx0
    set m : ℤ := -x.valuation with hm
    have hm1 : 1 ≤ m := by
      by_contra h
      push Not at h
      have : ‖x‖ ≤ 1 := by
        rw [hv]; exact zpow_le_one_of_nonpos₀ hp1.le (by omega)
      linarith
    set k : ℕ := (m - 1).toNat with hk
    have hkz : (k : ℤ) = m - 1 := by rw [hk]; exact Int.toNat_of_nonneg (by omega)
    set y : ℚ_[p] := ((p ^ k : ℕ) : ℚ_[p]) * x with hy
    have hyn : ‖y‖ = p := by
      rw [hy, norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p, hv, inv_pow,
        ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (by positivity), hkz]
      ring_nf; simp
    have hey : e y = 1 := by rw [hy, hpow, h1, one_pow]
    have hyM : ‖y‖ ≤ p := hyn.le
    rw [show e y = ((Additive.toMul (G y) : ℂ_[p]ˣ) : ℂ_[p]) from rfl, hGM y hyM,
      d_F_eq_one] at hey
    have hker : padicIntOfNormLeOne₃ ((p : ℚ_[p]) * y) (d_norm_p_mul_le y hyM) ∈
        IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker]; exact hey
    rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at hker
    have : ‖padicIntOfNormLeOne₃ ((p : ℚ_[p]) * y) (d_norm_p_mul_le y hyM)‖ = 1 := by
      rw [PadicInt.norm_def, coe_padicIntOfNormLeOne, norm_mul, Padic.norm_p, hyn,
        inv_mul_cancel₀ (by positivity)]
    linarith
  · have hxM : ‖x‖ ≤ p := h1.trans hp1.le
    show ((Additive.toMul (G x) : ℂ_[p]ˣ) : ℂ_[p]) = 1
    rw [hGM x hxM, d_F_eq_one]
    have : padicIntOfNormLeOne₃ ((p : ℚ_[p]) * x) (d_norm_p_mul_le x hxM) =
        (p : ℤ_[p]) * (padicIntOfNormLeOne₃ x h1) := by
      exact PadicInt.ext (by simp)
    rw [this, map_mul, map_natCast, ZMod.natCast_self, zero_mul]

theorem d_D1_thm : D1_Cut p := d_exists_e

section
variable {e : ℚ_[p] → ℂ_[p]}

theorem d_e_zero (he : IsAddCharWithIntegerKernel p e) : e 0 = 1 := (he.2 0).2 (by simp)

theorem d_e_nat (he : IsAddCharWithIntegerKernel p e) (n : ℕ) (x : ℚ_[p]) : e ((n : ℚ_[p]) * x) = e x ^ n := by
  induction n with
  | zero => simp [d_e_zero he]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, he.1, ih, pow_succ]

theorem d_e_mul_neg (he : IsAddCharWithIntegerKernel p e) (x : ℚ_[p]) : e x * e (-x) = 1 := by
  rw [← he.1, add_neg_cancel, d_e_zero he]

theorem d_e_ne_zero (he : IsAddCharWithIntegerKernel p e) (x : ℚ_[p]) : e x ≠ 0 :=
  left_ne_zero_of_mul_eq_one (d_e_mul_neg he x)

theorem d_e_neg (he : IsAddCharWithIntegerKernel p e) (x : ℚ_[p]) : e (-x) = (e x)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (d_e_mul_neg he x)).symm

theorem d_e_norm (he : IsAddCharWithIntegerKernel p e) (x : ℚ_[p]) : ‖e x‖ = 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖((p ^ k : ℕ) : ℚ_[p]) * x‖ ≤ 1 := by
    by_cases hx : x = 0
    · exact ⟨0, by simp [hx]⟩
    have hxpos : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
    have hq : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hxpos hq
    refine ⟨k, ?_⟩
    rw [norm_mul, Nat.cast_pow, norm_pow, Padic.norm_p]
    calc ((p : ℝ)⁻¹) ^ k * ‖x‖ ≤ ‖x‖⁻¹ * ‖x‖ :=
          mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)
  have h1 : e x ^ (p ^ k) = 1 := by rw [← d_e_nat he, (he.2 _).2 hk]
  have h2 : ‖e x‖ ^ (p ^ k) = 1 := by rw [← norm_pow, h1, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_pos (Fact.out : p.Prime).pos k).ne').1 h2

theorem addCharIntegerKernelFacts_holds : AddCharIntegerKernelFacts p := by
  intro e he
  refine ⟨d_e_zero he, d_e_ne_zero he, d_e_norm he, d_e_neg he, ?_⟩
  intro n x hx
  have hz : e x ^ (p ^ n) = 1 := by
    rw [← d_e_nat he]; apply (he.2 _).2; simpa using hx
  split_ifs with h1
  · have : e x = 1 := (he.2 x).2 h1
    simp [d_e_nat he, this]
  · have hne : e x ≠ 1 := fun h => h1 ((he.2 x).1 h)
    simp_rw [d_e_nat he]
    rw [geom_sum_eq hne, hz, sub_self, zero_div]

end

end
end AbsoluteGrothendieck.SecondMomentDistributions.D
