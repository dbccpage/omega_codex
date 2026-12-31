import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Forms.LevelOne

set_option autoImplicit false

open scoped MatrixGroups ModularForm Manifold Topology
open UpperHalfPlane hiding I
open Function.Periodic (qParam)
open ModularForm (E₄ E₆ discriminant)
open PowerSeries

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Forms

variable {R : Subring ℂ} {k : ℤ} {f : ℍ → ℂ} {χ t : SL(2, ℚ)}

abbrev toRat : SL(2, ℤ) →* SL(2, ℚ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℚ)

theorem slash_toRat (f : ℍ → ℂ) (k : ℤ) (γ : SL(2, ℤ)) : f ∣[k] toReal (toRat γ) = f ∣[k] γ := by
  rw [ModularForm.SL_slash]
  exact congrArg (fun g : GL (Fin 2) ℝ => f ∣[k] g) (by ext; simp)

def HasEntriesIn (R : Subring ℂ) (χ : SL(2, ℚ)) : Prop := ∀ a b, (χ a b : ℂ) ∈ R

theorem HasEntriesIn.mul (hχ : HasEntriesIn R χ) (ht : HasEntriesIn R t) : HasEntriesIn R (χ * t) :=
  fun a b => by
    simpa [Matrix.mul_apply] using add_mem (mul_mem (hχ a 0) (ht 0 b)) (mul_mem (hχ a 1) (ht 1 b))

theorem hasEntriesIn_toRat (γ : SL(2, ℤ)) : HasEntriesIn R (toRat γ) := fun a b => by simp

theorem hasEntriesIn_of_isIntegralAway {l : ℕ} (h0 : l ≠ 0) (hl : (l : ℂ)⁻¹ ∈ R)
    (hχ : IsIntegralAway l χ) : HasEntriesIn R χ := fun a b => by
  obtain ⟨n, m, h⟩ := hχ a b
  have h' : (l : ℂ) ^ n * χ a b = m := by exact_mod_cast h
  simpa [← h', h0] using mul_mem (pow_mem hl n) (intCast_mem R m)

theorem exists_mul_triangular (χ : SL(2, ℚ)) : ∃ γ : SL(2, ℤ), (toRat γ * χ) 1 0 = 0 := by
  by_cases h : χ 1 0 = 0
  · exact ⟨1, by simpa using h⟩
  obtain ⟨γ, h0, h1⟩ := (Rat.isCoprime_num_den (-χ 0 0 / χ 1 0)).symm.exists_SL2_row 1
  refine ⟨γ, ?_⟩
  have e : (toRat γ * χ) 1 0 = γ 1 0 * χ 0 0 + γ 1 1 * χ 1 0 := by simp [Matrix.mul_apply]
  rw [e, h0, h1, ← Rat.den_mul_eq_num, mul_assoc, div_mul_cancel₀ _ h]
  simp

theorem HasEntriesIn.exists_triangular (hχ : HasEntriesIn R χ) (γ : SL(2, ℤ)) :
    ∃ (δ : SL(2, ℤ)) (t : SL(2, ℚ)), t 1 0 = 0 ∧ HasEntriesIn R t ∧
      ∀ (k : ℤ) (f : ℍ → ℂ), (f ∣[k] toReal χ) ∣[k] γ = (f ∣[k] δ) ∣[k] toReal t := by
  obtain ⟨δ, h⟩ := exists_mul_triangular (χ * toRat γ)
  refine ⟨δ⁻¹, _, h, (hasEntriesIn_toRat δ).mul (hχ.mul (hasEntriesIn_toRat γ)), fun k f => ?_⟩
  simp only [← slash_toRat, ← SlashAction.slash_mul, map_mul, map_inv, inv_mul_cancel_left]

theorem diagonal_mul_of_triangular (ht : t 1 0 = 0) : t 0 0 * t 1 1 = 1 := by
  have h := t.det_coe
  rwa [Matrix.det_fin_two, ht, mul_zero, sub_zero] at h

theorem denom_triangular (ht : t 1 0 = 0) (τ : ℍ) : denom (toReal t) τ = (t 0 0 : ℂ)⁻¹ := by
  simp [denom, ht, eq_inv_of_mul_eq_one_right (diagonal_mul_of_triangular ht)]

theorem coe_triangular_smul (ht : t 1 0 = 0) (τ : ℍ) :
    ((toReal t • τ : ℍ) : ℂ) = (t 0 0 ^ 2 : ℚ) * τ + (t 0 0 * t 0 1 : ℚ) := by
  have h : num (toReal t) τ = t 0 0 * τ + t 0 1 := by simp [num]
  rw [coe_smul_of_det_pos (by simp), denom_triangular ht, h, div_inv_eq_mul]
  push_cast
  ring

theorem slash_triangular (ht : t 1 0 = 0) (k : ℤ) (f : ℍ → ℂ) :
    f ∣[k] toReal t = (t 0 0 : ℂ) ^ k • (f ∘ (toReal t • ·)) := by
  ext τ
  simp [ModularForm.slash_apply, denom_triangular ht, σ, mul_comm]

theorem zpow_mem_of_triangular (ht : t 1 0 = 0) (h : HasEntriesIn R t) (k : ℤ) : (t 0 0 : ℂ) ^ k ∈ R := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using pow_mem (h 0 0) n
  · simpa [eq_inv_of_mul_eq_one_right (diagonal_mul_of_triangular ht)] using pow_mem (h 1 1) n

theorem inv_den_mem {r : ℚ} (hr : (r : ℂ) ∈ R) : (r.den : ℂ)⁻¹ ∈ R := by
  obtain ⟨a, b, h⟩ := r.isCoprime_num_den
  have h' : (a : ℂ) * r.num + b * r.den = 1 := by exact_mod_cast h
  have hd : (r.den : ℂ) * r = r.num := by exact_mod_cast r.den_mul_eq_num
  rw [inv_eq_of_mul_eq_one_right (b := a * r + (b : ℂ)) (by linear_combination h' + a * hd)]
  exact add_mem (mul_mem (intCast_mem _ _) hr) (intCast_mem _ _)

theorem exists_eq_div_den {r : ℚ} (hr : 0 < r) : ∃ u : ℕ, u ≠ 0 ∧ (r : ℂ) = u / r.den := by
  have h := Rat.num_pos.mpr hr
  obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le h.le
  exact ⟨u, by omega, by rw [Rat.cast_def, hu, Int.cast_natCast]⟩

theorem hasFourierSeriesOver_comp (hR : IsCoefficientRing R) (hf : HasFourierSeriesOver R f) {r s : ℚ}
    (h0 : 0 < r) (hr : (r : ℂ) ∈ R) {φ : ℍ → ℍ} (hφ : ∀ τ, (φ τ : ℂ) = r * τ + s) :
    HasFourierSeriesOver R (f ∘ φ) := by
  rw [hasFourierSeriesOver_iff] at *
  obtain ⟨M, p, hM0, hM, hp, hf⟩ := hf
  obtain ⟨u, hu, e⟩ := exists_eq_div_den h0
  refine ⟨_, _, mul_ne_zero hM0 r.den_ne_zero, by simpa using mul_mem (inv_den_mem hr) hM,
    (expand_mem_seriesOver hu).mpr fun n => ?_, hf.comp hu r.den s (e ▸ hφ)⟩
  rw [coeff_rescale]
  exact mul_mem (pow_mem (by simpa [qParam, mul_div_assoc] using hR.exp_mem (s / M)) n) (hp n)

theorem sq_pos_of_triangular (ht : t 1 0 = 0) : 0 < t 0 0 ^ 2 :=
  sq_pos_of_ne_zero (left_ne_zero_of_mul_eq_one (diagonal_mul_of_triangular ht))

theorem hasFourierSeriesOver_slash_triangular (hR : IsCoefficientRing R) (hf : HasFourierSeriesOver R f)
    (ht : t 1 0 = 0) (h : HasEntriesIn R t) (k : ℤ) : HasFourierSeriesOver R (f ∣[k] toReal t) := by
  rw [slash_triangular ht]
  exact (hasFourierSeriesOver_comp hR hf (sq_pos_of_triangular ht) (by simpa using pow_mem (h 0 0) 2)
    (coe_triangular_smul ht)).smul (zpow_mem_of_triangular ht h k)

theorem finite_range_slash (hf : (Set.range fun γ : SL(2, ℤ) => f ∣[k] γ).Finite) (χ : SL(2, ℚ)) :
    (Set.range fun γ : SL(2, ℤ) => (f ∣[k] toReal χ) ∣[k] γ).Finite := by
  let H := CongruenceSubgroup.conjGL ⊤ (toReal χ)
  have : H.FiniteIndex := by
    have h := CongruenceSubgroup.finiteIndex_conjGL (Matrix.SpecialLinearGroup.toGL χ)
    rwa [show (Matrix.SpecialLinearGroup.toGL χ).map (Rat.castHom ℝ) = toReal χ from Units.ext rfl] at h
  refine (Set.finite_iUnion fun c : SL(2, ℤ) ⧸ H =>
    hf.image fun g => (g ∣[k] toReal χ) ∣[k] c.out⁻¹).subset (Set.range_subset_iff.mpr fun γ => ?_)
  obtain ⟨x, hx⟩ := QuotientGroup.mk_out_eq_mul H γ⁻¹
  obtain ⟨y, -, hy⟩ := CongruenceSubgroup.mem_conjGL.mp x.2
  refine Set.mem_iUnion.mpr ⟨QuotientGroup.mk γ⁻¹, _, ⟨y, rfl⟩, ?_⟩
  simp only [hx, ModularForm.SL_slash, ← SlashAction.slash_mul, hy, map_mul, map_inv]
  congr 1
  group

theorem isFormOver_slash (hR : IsCoefficientRing R) (hχ : HasEntriesIn R χ) (hf : IsFormOver R k f) :
    IsFormOver R k (f ∣[k] toReal χ) := by
  refine ⟨finite_range_slash hf.finite χ, fun γ => ?_⟩
  obtain ⟨δ, t, ht, h, e⟩ := hχ.exists_triangular γ
  rw [e]
  exact hasFourierSeriesOver_slash_triangular hR (hf.fourier δ) ht h k

theorem hasFourierSeriesOver_pow_div_triangular (hR : IsCoefficientRing R) (ht : t 1 0 = 0)
    (h : HasEntriesIn R t) {n : ℕ} (hn : t 0 0 ^ 2 < n) :
    HasFourierSeriesOver R (discriminant ^ n / discriminant ∣[(12 : ℤ)] toReal t) := by
  have hp := (isFormOver_discriminant hR).hasFourierSeriesOver.mem_seriesOver hasQSeries_discriminant
    one_ne_zero
  have hU := hasQSeries_discriminant.shift.hasFourierSeriesOver (R := R)
    fun n => by simpa using hp (n + 1)
  have hV := hasFourierSeriesOver_slash_triangular hR (hasFourierSeriesOver_qParam_div_discriminant hR)
    ht h (-12)
  obtain ⟨φ, hφ⟩ : ∃ φ : ℍ → ℍ, ∀ τ, (φ τ : ℂ) = (n - t 0 0 ^ 2 : ℚ) * τ + (-(t 0 0 * t 0 1) : ℚ) := by
    refine ⟨fun τ => ⟨_, ?_⟩, fun _ => rfl⟩
    simp only [Complex.add_im, Complex.mul_im, Complex.ratCast_im, Complex.ratCast_re, zero_mul, add_zero]
    exact mul_pos (Rat.cast_pos.mpr (sub_pos.mpr hn)) τ.im_pos
  have hX := hasFourierSeriesOver_comp hR ((hasQSeries_X 1).hasFourierSeriesOver (X_mem_seriesOver R))
    (sub_pos.mpr hn) (by simpa using sub_mem (natCast_mem R n) (pow_mem (h 0 0) 2)) hφ
  convert ((hU.pow n).mul hV).mul hX using 1
  ext τ
  have e : qParam 1 τ ^ n = qParam 1 (toReal t • τ : ℍ) * qParam 1 (φ τ) := by
    simp only [qParam, hφ, coe_triangular_smul ht, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [slash_triangular ht, coeff_zero_qExpansion_discriminant, sub_zero, Nat.cast_one,
    Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Pi.smul_apply, Function.comp_apply, div_pow, e,
    smul_eq_mul, zpow_neg]
  field_simp [Function.Periodic.qParam_ne_zero]

theorem exists_slash_discriminant_mul (hR : IsCoefficientRing R) (hχ : HasEntriesIn R χ) :
    ∃ (n : ℕ) (h : ℍ → ℂ), IsFormOver R (12 * n) h ∧
      (discriminant ∣[(12 : ℤ)] toReal χ) * h = discriminant ^ (n + 1) := by
  have hfin := finite_range_slash (isFormOver_discriminant hR).finite χ
  obtain ⟨n, hn⟩ := ((hfin.eventually_all (l := Filter.atTop)
      (p := fun g (n : ℕ) => HasFourierSeriesOver R (discriminant ^ (n + 1) / g))).mpr <| by
    rintro _ ⟨γ, rfl⟩
    obtain ⟨δ, t, ht, h, e⟩ := hχ.exists_triangular γ
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (t 0 0 ^ 2)] with n hn
    simp only [e, discriminant_slash]
    exact hasFourierSeriesOver_pow_div_triangular hR ht h (hn.trans (by simp))).exists
  refine ⟨n, discriminant ^ (n + 1) / discriminant ∣[(12 : ℤ)] toReal χ, ?_, ?_⟩
  · rw [show (12 * n : ℤ) = 12 * (n + 1 : ℕ) - 12 by omega]
    constructor <;> simp only [ModularForm.div_slash_SL2, pow_slash, discriminant_slash]
    · rw [Set.range_comp' (discriminant ^ (n + 1) / ·)]
      exact hfin.image _
    · exact fun γ => hn _ ⟨γ, rfl⟩
  · ext τ
    refine mul_div_cancel₀ _ ?_
    simp [ModularForm.slash_apply, ModularForm.discriminant_ne_zero, denom_ne_zero, zpow_ofNat]

theorem hasEntriesIn_bot_of_triangular (ht : t 1 0 = 0)
    (h : discriminant ∣[(12 : ℤ)] toReal t = discriminant) : HasEntriesIn ⊥ t := by
  obtain ⟨u, hu, e⟩ := exists_eq_div_den (sq_pos_of_triangular ht)
  have hv := (t 0 0 ^ 2).den_ne_zero
  generalize (t 0 0 ^ 2).den = v at e hv
  have ha := left_ne_zero_of_mul_eq_one (diagonal_mul_of_triangular ht)
  have h1 := (hasQSeries_discriminant.comp hu v _ (e ▸ coe_triangular_smul ht)).smul
    ((t 0 0 : ℂ) ^ (12 : ℤ))
  rw [← slash_triangular ht, h] at h1
  have h2 (n : ℕ) := congrArg (coeff n) (h1.unique (hasQSeries_discriminant.expand hv) (by simpa))
  simp only [coeff_C_mul, coeff_expand, coeff_rescale, zpow_ofNat] at h2
  have hΔ := ModularForm.discriminant_qExpansion_coeff_one
  obtain rfl : u = v := by
    apply Nat.dvd_antisymm <;> by_contra hd
    · simpa [hd, Nat.div_self hv.bot_lt, hΔ] using h2 v
    · simpa [hd, Nat.div_self hu.bot_lt, hΔ, ha, Function.Periodic.qParam_ne_zero] using h2 u
  have hsq : (t 0 0 : ℂ) ^ 2 = 1 := by
    simpa only [div_self (Nat.cast_ne_zero (R := ℂ).mpr hu), Rat.cast_pow] using e
  have h12 : (t 0 0 : ℂ) ^ 12 = 1 := by rw [pow_mul _ 2 6, hsq, one_pow]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp
    (show Complex.exp (2 * Real.pi * Complex.I * (t 0 0 * t 0 1)) = 1 by
      simpa [Nat.div_self hu.bot_lt, hΔ, h12, qParam] using h2 u)
  rw [mul_comm, mul_left_inj' Complex.two_pi_I_ne_zero] at hm
  have hd : (t 0 0 : ℂ) * t 1 1 = 1 := by exact_mod_cast diagonal_mul_of_triangular ht
  have h00 : (t 0 0 : ℂ) ∈ (⊥ : Subring ℂ) := by rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
  simp only [HasEntriesIn, Fin.forall_fin_two]
  refine ⟨⟨h00, ?_⟩, by simp [ht], ?_⟩
  · rw [show (t 0 1 : ℂ) = t 0 0 * m by linear_combination t 0 0 * hm - t 0 1 * hsq]
    exact mul_mem h00 (intCast_mem _ _)
  · rwa [show (t 1 1 : ℂ) = t 0 0 by linear_combination t 0 0 * hd - t 1 1 * hsq]

end MainClauses.AnabelianReciprocity.ProP.Seeds.Forms
