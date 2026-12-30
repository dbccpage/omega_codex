import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.LabelledConfigurations
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.SeriesProperties
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LegsBoundConsequence
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.LabelledConfigurationBounds MvPowerSeries

variable {B : Base} {R : Type} [CommRing R] [Algebra ℂ R]

theorem coeff_res (Q : B.P → Prop) (Φ : MvPowerSeries B.P R) (μ : B.P →₀ ℕ) :
    coeff μ (res Q Φ) = if ∀ p ∈ μ.support, Q p then coeff μ Φ else 0 := rfl

theorem coeff_csmul (c : ℂ) (Φ : MvPowerSeries B.P R) (μ : B.P →₀ ℕ) :
    coeff μ (c • Φ) = c • coeff μ Φ := rfl

theorem res_one (Q : B.P → Prop) : res Q (1 : MvPowerSeries B.P R) = 1 := by
  ext μ
  rw [coeff_res, coeff_one]
  by_cases h : μ = 0 <;> simp [h]

theorem res_mul (Q : B.P → Prop) (Φ Ψ : MvPowerSeries B.P R) :
    res Q (Φ * Ψ) = res Q Φ * res Q Ψ := by
  ext μ
  rw [coeff_res, coeff_mul, coeff_mul]
  split_ifs with h
  · refine Finset.sum_congr rfl fun x hx => ?_
    have e : x.1 + x.2 = μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    have h1 : ∀ p ∈ x.1.support, Q p := fun p hp => h p (by
      rw [← e]; simp only [Finsupp.mem_support_iff, Finsupp.add_apply] at hp ⊢; omega)
    have h2 : ∀ p ∈ x.2.support, Q p := fun p hp => h p (by
      rw [← e]; simp only [Finsupp.mem_support_iff, Finsupp.add_apply] at hp ⊢; omega)
    rw [coeff_res, coeff_res, if_pos h1, if_pos h2]
  · refine (Finset.sum_eq_zero fun x hx => ?_).symm
    have e : x.1 + x.2 = μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rw [coeff_res, coeff_res]
    split_ifs with h1 h2
    · refine (h fun p hp => ?_).elim
      rw [← e] at hp
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply] at hp
      by_cases hp1 : x.1 p = 0
      · exact h2 p (by simp only [Finsupp.mem_support_iff]; omega)
      · exact h1 p (Finsupp.mem_support_iff.2 hp1)
    all_goals simp

theorem res_pow (Q : B.P → Prop) (Φ : MvPowerSeries B.P R) (k : ℕ) :
    res Q (Φ ^ k) = res Q Φ ^ k := by
  induction k with
  | zero => simp [res_one]
  | succ k ih => rw [pow_succ, pow_succ, res_mul, ih]

theorem res_res (Q : B.P → Prop) (Φ : MvPowerSeries B.P R) : res Q (res Q Φ) = res Q Φ := by
  ext μ; simp only [coeff_res]; split_ifs <;> rfl

theorem res_smul (Q : B.P → Prop) (c : ℂ) (Φ : MvPowerSeries B.P R) :
    res Q (c • Φ) = c • res Q Φ := by
  ext μ; rw [coeff_csmul, coeff_res, coeff_res, coeff_csmul]; split_ifs <;> simp

theorem res_sub (Q : B.P → Prop) (Φ Ψ : MvPowerSeries B.P R) :
    res Q (Φ - Ψ) = res Q Φ - res Q Ψ := by
  ext μ; rw [map_sub, coeff_res, coeff_res, coeff_res, map_sub]; split_ifs <;> simp

theorem mexp_res_comm (Q : B.P → Prop) (L : MvPowerSeries B.P R) :
    powerSeriesExp (res Q L) = res Q (powerSeriesExp L) := by
  ext μ
  have e : ∀ Φ : MvPowerSeries B.P R, coeff μ (powerSeriesExp Φ) =
      ∑ k ∈ Finset.range (μ.sum (fun _ k => k) + 1), ((k.factorial : ℂ)⁻¹) • coeff μ (Φ ^ k) := fun Φ => rfl
  rw [coeff_res, e, e]
  simp only [← res_pow, coeff_res]
  split_ifs <;> simp

def Agree (M : ℝ) (Φ Ψ : MvPowerSeries B.P R) : Prop :=
  ∀ μ : B.P →₀ ℕ, (len μ : ℝ) ≤ M → coeff μ Φ = coeff μ Ψ

theorem agree_mul (hmono : ∀ μ μ' : B.P →₀ ℕ, len (μ + μ') = len μ * len μ' ∧ 1 ≤ len μ) {M : ℝ}
    {Φ Φ' Ψ Ψ' : MvPowerSeries B.P R}
    (h1 : Agree M Φ Φ') (h2 : Agree M Ψ Ψ') : Agree M (Φ * Ψ) (Φ' * Ψ') := by
  intro μ hμ
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have e : x.1 + x.2 = μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  have hl := (hmono x.1 x.2).1
  rw [e] at hl
  have a1 : len x.1 ≤ len μ := by
    rw [hl]; exact Nat.le_mul_of_pos_right _ (hmono x.2 x.1).2
  have a2 : len x.2 ≤ len μ := by
    rw [hl]; exact Nat.le_mul_of_pos_left _ (hmono x.1 x.2).2
  rw [h1 x.1 ((Nat.cast_le.2 a1).trans hμ), h2 x.2 ((Nat.cast_le.2 a2).trans hμ)]

theorem pow_le_len {t : ℝ} (ht : 0 ≤ t) (μ : B.P →₀ ℕ) (h : ∀ p ∈ μ.support, t ≤ nm p) :
    t ^ (μ.sum fun _ k => k) ≤ (len μ : ℝ) := by
  unfold len
  simp only [Finsupp.prod, Finsupp.sum, Nat.cast_prod, Nat.cast_pow]
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun p _ => pow_nonneg ht _) fun p hp => pow_le_pow_left₀ ht (h p hp) _

theorem agree_mexp_partial_sum (hM : MeanValueSeriesProperties.FormalExponentialProperties) (Q : B.P → Prop) (L : MvPowerSeries B.P R) (hQ : res Q L = L)
    (h0 : coeff 0 L = 0) {t M : ℝ} (n : ℕ) (ht : 1 ≤ t) (hlarge : ∀ p, Q p → t ≤ nm p)
    (hn : M < t ^ (n + 1)) :
    Agree M (powerSeriesExp L) (∑ k ∈ Finset.range (n + 1), ((k.factorial : ℂ)⁻¹) • L ^ k) := by
  intro μ hμ
  simp only [map_sum, coeff_csmul]
  by_cases hd : μ.sum (fun _ k => k) ≤ n
  · exact (hM B.toPlaces R).2.2.1 L μ n h0 hd
  · have hnot : ¬ ∀ p ∈ μ.support, Q p := by
      intro hall
      have h1 := pow_le_len (zero_le_one.trans ht) μ fun p hp => hlarge p (hall p hp)
      have h2 : t ^ (n + 1) ≤ t ^ (μ.sum fun _ k => k) := pow_le_pow_right₀ ht (by omega)
      linarith
    have hz : ∀ k, coeff μ (L ^ k) = 0 := fun k => by
      rw [← hQ, ← res_pow, coeff_res, if_neg hnot]
    have e : coeff μ (powerSeriesExp L) =
      ∑ k ∈ Finset.range (μ.sum (fun _ k => k) + 1), ((k.factorial : ℂ)⁻¹) • coeff μ (L ^ k) := rfl
    simp [e, hz]

theorem lin_apply (l : B.P → R) (μ : B.P →₀ ℕ) :
    coeff μ (lin l) = ∑ p ∈ μ.support, if μ = Finsupp.single p 1 then l p else 0 := rfl

theorem quad_apply (μ : B.P →₀ ℕ) : coeff μ (quad : MvPowerSeries B.P R) =
    ∑ p ∈ μ.support, if μ = Finsupp.single p 1 + Finsupp.single (bar p) 1 then 1 else 0 := rfl

theorem lin_single (l : B.P → R) (p : B.P) : coeff (Finsupp.single p 1) (lin l) = l p := by
  rw [lin_apply]; simp [Finsupp.support_single_ne_zero]

theorem lin_other (l : B.P → R) (μ : B.P →₀ ℕ) (h : ∀ p, μ ≠ Finsupp.single p 1) :
    coeff μ (lin l) = 0 := by
  rw [lin_apply]; exact Finset.sum_eq_zero fun p _ => if_neg (h p)

theorem lin_split (l l' : B.P → R) (a b : ℝ) (hab : a ≤ b) (hl : ∀ p, (nm p : ℝ) ≤ b → l' p = l p) :
    lin l' = res (fun p => (nm p : ℝ) ≤ a) (lin l) + res (fun p => a < nm p ∧ (nm p : ℝ) ≤ b) (lin l) +
      res (fun p => b < nm p) (lin l') := by
  ext μ
  simp only [map_add, coeff_res]
  by_cases h : ∃ p, μ = Finsupp.single p 1
  · obtain ⟨p, rfl⟩ := h
    simp only [lin_single, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton, forall_eq]
    by_cases h1 : (nm p : ℝ) ≤ a
    · have h2 := h1.trans hab
      simp [h1, h2, not_lt.2 h1, not_lt.2 h2, hl p h2]
    · by_cases h2 : (nm p : ℝ) ≤ b
      · simp [h1, h2, not_le.1 h1, not_lt.2 h2, hl p h2]
      · simp [h1, h2, not_le.1 h2]
  · simp only [not_exists] at h
    simp [lin_other _ μ h]

theorem quad_split (hbar : ∀ p : B.P, nm (bar p) = nm p) (a : ℝ) :
    (quad : MvPowerSeries B.P R) = res (fun p => (nm p : ℝ) ≤ a) quad + res (fun p => a < nm p) quad := by
  ext μ
  simp only [map_add, coeff_res]
  by_cases h : ∃ p, μ = Finsupp.single p 1 + Finsupp.single (bar p) 1
  · obtain ⟨p, hp⟩ := h
    have hs : ∀ q ∈ μ.support, nm q = nm p := by
      intro q hq
      rw [hp, Finsupp.mem_support_iff] at hq
      by_cases h1 : q = p
      · rw [h1]
      · by_cases h2 : q = bar p
        · rw [h2, hbar]
        · simp [Finsupp.single_apply, Ne.symm h1, Ne.symm h2] at hq
    have hm : p ∈ μ.support := by
      rw [hp, Finsupp.mem_support_iff]; simp
    by_cases h1 : (nm p : ℝ) ≤ a
    · rw [if_pos fun q hq => by rw [hs q hq]; exact h1, if_neg fun hh => absurd (hh p hm) (not_lt.2 h1), add_zero]
    · rw [if_neg fun hh => h1 (hh p hm), if_pos fun q hq => by rw [hs q hq]; exact not_le.1 h1, zero_add]
  · simp only [not_exists] at h
    have : coeff μ (quad : MvPowerSeries B.P R) = 0 := by
      rw [quad_apply]; exact Finset.sum_eq_zero fun p _ => if_neg (h p)
    simp [this]

theorem res_lin_zero (Q : B.P → Prop) (l : B.P → R) : coeff 0 (res Q (lin l)) = 0 := by
  simp [coeff_res, lin_apply]

theorem res_quad_zero (Q : B.P → Prop) : coeff 0 (res Q (quad : MvPowerSeries B.P R)) = 0 := by
  simp [coeff_res, quad_apply]

theorem quadraticExpSeries_agree (hM : MeanValueSeriesProperties.FormalExponentialProperties) (hmono : MeanValueSeriesProperties.Mono) (hB : B.toPlaces.HasBoundedNormMultiplicity) (l l' : B.P → R)
    {Y₁ Z M t : ℝ} (n : ℕ) (ht : 1 ≤ t) (htY : t ≤ Y₁) (hYZ : Y₁ ≤ Z) (hn : M < t ^ (n + 1))
    (hl : ∀ p, (nm p : ℝ) ≤ Z → l' p = l p) :
    Agree M (QuadraticExpSeries l') (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      (((a.factorial : ℂ)⁻¹) * ((b.factorial : ℂ)⁻¹) * ((k.factorial : ℂ)⁻¹) * (-(1 / 2 : ℂ)) ^ k) •
        (res (fun p => (nm p : ℝ) ≤ Y₁) (QuadraticExpSeries l) *
          res (fun p => Y₁ < nm p ∧ (nm p : ℝ) ≤ Z) (lin l) ^ a *
          res (fun p => Z < nm p) (lin l') ^ b *
          res (fun p => Y₁ < nm p) quad ^ k)) := by
  have hP := hmono B.toPlaces hB
  set M₁ := res (fun p => Y₁ < nm p ∧ (nm p : ℝ) ≤ Z) (lin l) with hM₁
  set M₂ := res (fun p => Z < nm p) (lin l') with hM₂
  set Q₁ := res (fun p => Y₁ < nm p) (quad : MvPowerSeries B.P R) with hQ₁
  set S := res (fun p => (nm p : ℝ) ≤ Y₁) (lin l - (1 / 2 : ℂ) • quad) with hS
  have z0 : coeff 0 S = 0 := by
    rw [hS, res_sub, res_smul, map_sub, coeff_csmul, res_lin_zero, res_quad_zero, smul_zero, sub_zero]
  have z1 : coeff 0 M₁ = 0 := res_lin_zero _ _
  have z2 : coeff 0 M₂ = 0 := res_lin_zero _ _
  have z3 : coeff 0 ((-(1 / 2 : ℂ)) • Q₁) = 0 := by rw [coeff_csmul, hQ₁, res_quad_zero, smul_zero]
  have hA := (hM B.toPlaces R).1
  have split : lin l' - (1 / 2 : ℂ) • quad = S + M₁ + M₂ + (-(1 / 2 : ℂ)) • Q₁ := by
    have e1 := lin_split l l' Y₁ Z hYZ hl
    have e2 := quad_split (R := R) (fun p => (hP.1 p).2.1) Y₁
    rw [hS, res_sub, res_smul, hM₁, hM₂, hQ₁]
    conv_lhs => rw [e1, e2]
    module
  have e : QuadraticExpSeries l' = res (fun p => (nm p : ℝ) ≤ Y₁) (QuadraticExpSeries l) * powerSeriesExp M₁ * powerSeriesExp M₂ *
      powerSeriesExp ((-(1 / 2 : ℂ)) • Q₁) := by
    rw [QuadraticExpSeries, split, hA _ _ (by rw [map_add, map_add, z0, z1, z2, add_zero, add_zero]) z3,
      hA _ _ (by rw [map_add, z0, z1, add_zero]) z2, hA _ _ z0 z1, hS,
      mexp_res_comm, QuadraticExpSeries]
  have hm : ∀ μ μ' : B.P →₀ ℕ, len (μ + μ') = len μ * len μ' ∧ 1 ≤ len μ :=
    fun μ μ' => ⟨(hP.2.2.2.1 μ μ').1, (hP.2.2.2.1 μ μ').2.1⟩
  have A1 := agree_mexp_partial_sum hM _ M₁ (res_res _ _) z1 (M := M) n ht (fun p hp => htY.trans hp.1.le) hn
  have A2 := agree_mexp_partial_sum hM _ M₂ (res_res _ _) z2 (M := M) n ht (fun p hp => (htY.trans hYZ).trans hp.le) hn
  have A3 := agree_mexp_partial_sum hM (fun p => Y₁ < nm p) ((-(1 / 2 : ℂ)) • Q₁) (by rw [res_smul, hQ₁, res_res]) z3
    (M := M) n ht (fun p hp => htY.trans hp.le) hn
  have A := agree_mul hm (agree_mul hm (agree_mul hm (fun μ _ => rfl :
    Agree M (res (fun p => (nm p : ℝ) ≤ Y₁) (QuadraticExpSeries l)) _) A1) A2) A3
  rw [← e] at A
  intro μ hμ
  rw [A μ hμ]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, smul_pow, mul_smul_comm, smul_mul_assoc, smul_smul]
  conv_rhs => rw [Finset.sum_comm]; enter [2, b]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
  congr 1
  ring

end ArtinGaloisProofs.LegsBoundConsequence
