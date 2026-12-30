import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.PolynomialSeries
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.EigenformOrthogonality
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
open Cv
variable {Om : Type} [Field Om]

def InverseRootPolynomial (s : Om) (B : Multiset Om) : Om[X] := ((B.map fun b => 1 - C b * X).prod).comp (C s * X)

theorem Lp_eval (s : Om) (B : Multiset Om) (T : Om) : (InverseRootPolynomial s B).eval T = InverseLocalEulerFactorValue B (s * T) := by
  simp [InverseRootPolynomial, InverseLocalEulerFactorValue, eval_comp, eval_multiset_prod]
theorem Lp_zero (s : Om) (B : Multiset Om) : (InverseRootPolynomial s B).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, Lp_eval]; simp [InverseLocalEulerFactorValue]
theorem Lp_ne (s : Om) (B : Multiset Om) : InverseRootPolynomial s B ≠ 0 := fun h => by have := Lp_zero s B; simp [h] at this
theorem Lc_neg (B : Multiset Om) {i : ℤ} (h : i < 0) : EulerPolynomialCoeff B i = 0 := by simp [EulerPolynomialCoeff, not_le.mpr h]
theorem Lc_zero (B : Multiset Om) : EulerPolynomialCoeff B 0 = 1 := by simpa [EulerPolynomialCoeff, InverseRootPolynomial] using Lp_zero 1 B
theorem Lp_coeff (s : Om) (B : Multiset Om) (i : ℕ) : (InverseRootPolynomial s B).coeff i = s ^ i * EulerPolynomialCoeff B i := by
  rw [InverseRootPolynomial, comp_C_mul_X_coeff, mul_comm, EulerPolynomialCoeff, if_pos (by omega), Int.toNat_natCast]
theorem Lc_fin (B : Multiset Om) (i : ℤ) (d : ℕ) (hd : d ≠ 0) : {n : ℕ | EulerPolynomialCoeff B (i - n * d) ≠ 0}.Finite := by
  refine (Set.finite_le_nat i.toNat).subset fun n hn => ?_
  by_contra h
  apply hn (Lc_neg _ _)
  have : (n : ℤ) ≤ n * d := by exact_mod_cast Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hd)
  simp only [Set.mem_ofPred_eq] at h; omega

theorem map_conv {Y Y' : Type} [AddCommGroup Y] [Module Om Y] [AddCommGroup Y'] [Module Om Y'] (Φ : Y →ₗ[Om] Y')
    (s : ℕ → Om) (hs : {n | s n ≠ 0}.Finite) (u : ℕ → Y) : Φ (∑ᶠ n, s n • u n) = ∑ᶠ n, s n • Φ (u n) := by
  have := Φ.toAddMonoidHom.map_finsum (f := fun n => s n • u n) (hs.subset fun n hn h => hn (by simp [h]))
  simpa using this

theorem map_Pw_of_intertwining {Y Y' : Type} [AddCommGroup Y] [Module Om Y] [AddCommGroup Y'] [Module Om Y'] (Φ : Y →ₗ[Om] Y')
    (R : ℕ → Y → Y) (R' : ℕ → Y' → Y') (h : ∀ i y, Φ (R i y) = R' i (Φ y)) (l : List Om) (n : ℕ) (y : Y) :
    Φ (OperatorProductCoeff R l n y) = OperatorProductCoeff R' l n (Φ y) := by
  induction l generalizing n with
  | nil => simp only [OperatorProductCoeff]; split_ifs <;> simp
  | cons a l ih => simp [OperatorProductCoeff, h, ih]

variable {A : Type} [CommRing A] [Algebra Om A]

theorem zc_sp_Lp_eq_algebraMap (s : Om) (B : Multiset Om) (i : ℤ) : zc (sp A (InverseRootPolynomial s B)) i = algebraMap Om A (s ^ i * EulerPolynomialCoeff B i) := by
  by_cases h : i < 0
  · rw [intCoeff_of_neg₂ _ h, Lc_neg _ h]; simp
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp h)
    rw [zc_natCast_eq_coeff, sp, coeff_coe, coeff_map, Lp_coeff, zpow_natCast]

theorem Pw_one_eq_coeff_prod_rescale (P : ℕ → A) (l : List Om) (n : ℕ) : OperatorProductCoeff (fun i x => P i * x) l n 1 =
    PowerSeries.coeff n (l.map fun y => PowerSeries.rescale (algebraMap Om A y) (PowerSeries.mk P)).prod := by
  induction l generalizing n with
  | nil => simp [OperatorProductCoeff, PowerSeries.coeff_one]
  | cons a l ih =>
    simp only [OperatorProductCoeff, ih, List.map_cons, List.prod_cons, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_rescale, PowerSeries.coeff_mk, Algebra.smul_def, map_pow, mul_assoc]

theorem zc_mul_prod_eq_smul_finsum (s u : Om) (B w : Multiset Om) (f g : Om → Om) (P : ℕ → A) (d : ℕ) (hd : d ≠ 0) (i : ℤ) (hs : s ≠ 0)
    (h : ∀ y, u * f y = g y * s ^ d) :
    zc (sp A (InverseRootPolynomial s B) * (w.map fun y => sg (f y) d hd (PowerSeries.rescale (algebraMap Om A u) (PowerSeries.mk P))).prod) i =
      s ^ i • ∑ᶠ n : ℕ, EulerPolynomialCoeff B (i - n * d) • OperatorProductCoeff (fun i x => P i * x) (w.map g).toList n 1 := by
  have : (w.map fun y => sg (f y) d hd (PowerSeries.rescale (algebraMap Om A u) (PowerSeries.mk P))).prod =
      PowerSeries.expand d hd (PowerSeries.rescale (algebraMap Om A (s ^ d))
        ((w.map g).toList.map fun y => PowerSeries.rescale (algebraMap Om A y) (PowerSeries.mk P)).prod) := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList, map_multiset_prod, map_multiset_prod]
    simp only [Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun y _ => ?_
    simp only [sg, Function.comp, PowerSeries.rescale_rescale, RingHom.comp_apply, ← map_mul, h]; rfl
  rw [this, zc_mul_expand_eq_finsum]
  have h2 := map_conv (LinearMap.lsmul Om A (s ^ i)) _ (Lc_fin B i d hd) fun n => OperatorProductCoeff (fun i x => P i * x) (w.map g).toList n 1
  simp only [LinearMap.lsmul_apply] at h2
  rw [h2]
  refine finsum_congr fun n => ?_
  rw [zc_sp_Lp_eq_algebraMap, PowerSeries.coeff_rescale, ← Pw_one_eq_coeff_prod_rescale, ← map_pow, ← mul_assoc, ← map_mul, ← Algebra.smul_def, smul_smul]
  congr 1
  rw [zpow_sub₀ hs, ← Nat.cast_mul, zpow_natCast, ← pow_mul, mul_comm d]; field_simp

theorem den_poly (B : Multiset Om) (P : ℕ → A) (n₀ : ℕ) (u : Om)
    (h : ∀ n, n₀ ≤ n → ∑ i ∈ Finset.range (n + 1), EulerPolynomialCoeff B i • P (n - i) = 0) :
    ∃ N : A[X], sp A (InverseRootPolynomial u B) * PowerSeries.rescale (algebraMap Om A u) (PowerSeries.mk P) = N := by
  refine ⟨PowerSeries.trunc n₀ (sp A (InverseRootPolynomial u B) * PowerSeries.rescale (algebraMap Om A u) (PowerSeries.mk P)), ?_⟩
  ext n
  rw [coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with hn
  · rfl
  · have := congrArg (u ^ n • ·) (h n (not_lt.mp hn))
    simp only [smul_zero, Finset.smul_sum] at this
    rw [← this, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [sp, coeff_coe, coeff_map, Lp_coeff, PowerSeries.coeff_rescale, PowerSeries.coeff_mk, ← map_pow, ← mul_assoc, ← map_mul, ← Algebra.smul_def, smul_smul]
    congr 1
    have : n = i + (n - i) := by simp only [Finset.mem_range] at hi; omega
    conv_rhs => rw [this, pow_add]
    ring

theorem algA [IsAlgClosed Om] (P M : ℕ → A) (β : A) (Bp Bm B B' Bw Bw' w : Multiset Om) (n₀ dx e : ℕ) (hd : dx ≠ 0) (a a' : ℤ)
    (c ε γ cw q r₁ r₂ : Om) (n d Q : Om[X]) (hc : c ≠ 0) (hε : ε ≠ 0) (hq : q ≠ 0) (hr : r₁ ≠ 0) (hr2 : r₂ = r₁ * q ^ dx) (hw : 0 ∉ w) (hn : n ≠ 0)
    (hP : ∀ n, n₀ ≤ n → ∑ i ∈ Finset.range (n + 1), EulerPolynomialCoeff Bp i • P (n - i) = 0)
    (hM : ∀ n, n₀ ≤ n → ∑ i ∈ Finset.range (n + 1), EulerPolynomialCoeff Bm i • M (n - i) = 0)
    (hco : ∀ b ∈ Bp, ∀ b' ∈ Bm, b * b' ≠ r₁ * r₂)
    (h1 : ∀ e : ℤ, ∑ᶠ n : ℕ, (EulerPolynomialCoeff B (e - n * dx) * (c / r₁) ^ n) • P n =
      ∑ᶠ n : ℕ, (γ * EulerPolynomialCoeff B' (a + dx - e - n * dx) / q ^ (a + dx - e - n * dx) * c * r₂ * (c * r₂)⁻¹ ^ n) • (β * M n))
    (h2 : ∀ T, T ≠ 0 → InverseLocalEulerFactorValue B T * d.eval (c * T ^ dx) = ε * T ^ a * n.eval (c * T ^ dx) * InverseLocalEulerFactorValue B' (q * T)⁻¹)
    (h3 : ∀ T, T ^ e * InverseLocalEulerFactorValue Bw T = Q.eval T * (w.map fun y => n.eval (y * T ^ dx)).prod)
    (h4 : ∀ T, T ≠ 0 → InverseLocalEulerFactorValue Bw T * (w.map fun y => d.eval (y * T ^ dx)).prod =
      cw * T ^ a' * (w.map fun y => n.eval (y * T ^ dx)).prod * InverseLocalEulerFactorValue Bw' (q * T)⁻¹) (j : ℤ) :
    ε ^ w.card • ∑ᶠ n : ℕ, EulerPolynomialCoeff Bw (j - n * dx) • OperatorProductCoeff (fun i x => P i * x) (w.map (· / r₁)).toList n 1 =
      (cw * w.prod * (γ * r₂) ^ w.card * q⁻¹ ^ (a' + w.card * dx - j)) • (β ^ w.card *
        ∑ᶠ n : ℕ, EulerPolynomialCoeff Bw' (a' + w.card * dx - j - n * dx) • OperatorProductCoeff (fun i x => M i * x) (w.map fun y => (y * r₁)⁻¹).toList n 1) := by
  have hr2' : r₂ ≠ 0 := hr2 ▸ mul_ne_zero hr (pow_ne_zero _ hq)
  obtain ⟨Np, hNp⟩ := den_poly Bp P n₀ r₁⁻¹ hP
  obtain ⟨Nm, hNm⟩ := den_poly Bm M n₀ r₂⁻¹ hM
  obtain ⟨N, hN, hN2⟩ := step1 (InverseRootPolynomial 1 B) (InverseRootPolynomial q⁻¹ B') n d _ _ _ _ Np Nm c ε ((γ * r₂) • β) dx hd a hc hε (Lp_ne _ _) (Lp_zero _ _) hNp hNm
    (fun t ht h h' => by
      rw [Lp_eval, InverseLocalEulerFactorValue, Multiset.prod_eq_zero_iff, Multiset.mem_map] at h h'
      obtain ⟨b, hb, h⟩ := h
      obtain ⟨b', hb', h'⟩ := h'
      apply hco b hb b' hb'
      rw [sub_eq_zero] at h h'
      field_simp at h h'
      apply mul_left_cancel₀ ht
      linear_combination (-b') * h - r₁ * h')
    (fun e => by
      have h5 := map_conv (LinearMap.mulLeft Om (algebraMap Om A c * (γ * r₂) • β)) (fun n => q⁻¹ ^ (a + dx - e - n * dx) * EulerPolynomialCoeff B' (a + dx - e - n * dx))
        ((Lc_fin B' (a + dx - e) dx hd).subset fun n hn h => hn (by simp [h])) fun n => (c⁻¹ ^ n * r₂⁻¹ ^ n) • M n
      simp only [sg, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, zc_mul_expand_eq_finsum, zc_sp_Lp_eq_algebraMap, PowerSeries.coeff_rescale,
        PowerSeries.coeff_mk, ← map_pow, ← Algebra.smul_def, smul_smul, LinearMap.mulLeft_apply] at h5 ⊢
      refine Eq.trans (finsum_congr fun n => ?_) ((h1 e).trans (Eq.trans ?_ h5.symm))
      · rw [div_eq_mul_inv, mul_pow]; simp
      · refine finsum_congr fun n => ?_
        rw [smul_mul_smul_comm, smul_smul]; congr 1; rw [inv_zpow, div_eq_mul_inv]; ring)
    (fun T hT => by rw [Lp_eval, Lp_eval, one_mul, ← mul_inv]; exact h2 T hT)
  have := step2 (InverseRootPolynomial 1 Bw) (InverseRootPolynomial q⁻¹ Bw') n d Q _ _ _ N Nm ε cw _ dx hd a' e w hw hn (Lp_zero _ _) hN hNm hN2
    (fun T => by rw [Lp_eval, one_mul]; exact h3 T) (fun T hT => by rw [Lp_eval, Lp_eval, one_mul, ← mul_inv]; exact h4 T hT) j
  rw [zc_mul_prod_eq_smul_finsum 1 r₁⁻¹ Bw w (fun y => y) (· / r₁) P dx hd j one_ne_zero (fun y => by ring),
    zc_mul_prod_eq_smul_finsum q⁻¹ r₂⁻¹ Bw' w (fun y => y⁻¹) (fun y => (y * r₁)⁻¹) M dx hd _ (inv_ne_zero hq) (fun y => by rw [hr2]; ring)] at this
  simp only [← Algebra.smul_def, one_zpow, one_smul, _root_.smul_pow, smul_smul, smul_mul_smul_comm] at this
  exact this
end PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
