import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EigenSectionExistence.TranslationLaw

noncomputable section

open Classical Finset

namespace PadicSections.G.TranslationProjectors

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.CharacterMembership PadicSections.G.EigenSymmetricSections PadicSections.G.BicharacterTranslation

theorem characterPowerFactor_ne_zero {Ω : Type} [Field Ω] {χ : Ω} (hχ : χ ≠ 0) (j : ℕ) : kp χ j ≠ 0 := by
  induction j with
  | zero => simp [kp]
  | succ j ih => simp only [kp]; exact mul_ne_zero ih (pow_ne_zero _ hχ)

def EigenspaceProjector₃ {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (U : Module.End Ω V) (N : ℕ) (ζ : Ω)
    (v : V) : V :=
  ∑ j ∈ range N, (ζ⁻¹) ^ j • (U ^ j) v

theorem apply_eigenProjection_eq_smul {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (U : Module.End Ω V)
    {N : ℕ} (hN : 0 < N) {v : V} (hv : (U ^ N) v = v) {ζ : Ω} (hζ : ζ ^ N = 1) :
    U (EigenspaceProjector₃ U N ζ v) = ζ • EigenspaceProjector₃ U N ζ v := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hζ0 : ζ ≠ 0 := by rintro rfl; simp at hζ
  have hinv : (ζ⁻¹) ^ M = ζ := by
    have : ζ ^ M * ζ = 1 := by rw [← pow_succ]; exact hζ
    rw [inv_pow, eq_inv_of_mul_eq_one_left this, inv_inv]
  unfold EigenspaceProjector₃
  rw [map_sum, smul_sum]
  simp only [map_smul]
  rw [sum_range_succ, sum_range_succ' (fun j => ζ • (ζ⁻¹) ^ j • (U ^ j) v)]
  have e1 : (U * U ^ M) v = v := by rw [← pow_succ']; exact hv
  rw [← Module.End.mul_apply, e1, hinv, pow_zero, pow_zero, one_smul, Module.End.one_apply]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [← Module.End.mul_apply, ← pow_succ', smul_smul]
  congr 1
  rw [pow_succ, mul_comm, mul_assoc, inv_mul_cancel₀ hζ0, mul_one]

theorem exists_Pj_pow_ne_zero {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (U : Module.End Ω V)
    {N : ℕ} (hN : 0 < N) {ξ : Ω} (hξ : IsPrimitiveRoot ξ N) (hN0 : (N : Ω) ≠ 0)
    {v : V} (hv0 : v ≠ 0) : ∃ i < N, EigenspaceProjector₃ U N (ξ ^ i) v ≠ 0 := by
  have hsum : ∑ i ∈ range N, EigenspaceProjector₃ U N (ξ ^ i) v = (N : Ω) • v := by
    unfold EigenspaceProjector₃
    rw [sum_comm]
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [sum_range_succ']
    simp only [pow_zero, one_smul, Module.End.one_apply, sum_const, card_range]
    have h0 : ∀ j ∈ range M, ∑ i ∈ range (M + 1), ((ξ ^ i)⁻¹) ^ (j + 1) • (U ^ (j + 1)) v = 0 := by
      intro j hj
      rw [← sum_smul]
      have hx : ((ξ ^ (j + 1))⁻¹) ≠ 1 := by
        rw [Ne, inv_eq_one]
        exact hξ.pow_ne_one_of_pos_of_lt (by omega) (by simp at hj; omega)
      have hxN : ((ξ ^ (j + 1))⁻¹) ^ (M + 1) = 1 := by
        rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hξ.pow_eq_one, one_pow, inv_one]
      have : ∑ i ∈ range (M + 1), ((ξ ^ i)⁻¹) ^ (j + 1) = 0 := by
        have e : ∀ i, ((ξ ^ i)⁻¹) ^ (j + 1) = ((ξ ^ (j + 1))⁻¹) ^ i := by
          intro i; rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
        simp only [e]
        rw [geom_sum_eq hx, hxN, sub_self, zero_div]
      rw [this, zero_smul]
    rw [sum_eq_zero h0, zero_add, Nat.cast_smul_eq_nsmul]
  have hne : ∑ i ∈ range N, EigenspaceProjector₃ U N (ξ ^ i) v ≠ 0 := by
    rw [hsum]; exact smul_ne_zero hN0 hv0
  obtain ⟨i, hi, h⟩ := exists_ne_zero_of_sum_ne_zero hne
  exact ⟨i, by simpa using hi, h⟩

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
variable {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
include hT

omit hT in
theorem Tw_pow_nu {ν : ℕ} {w : T.M} (hw : ν • w ∈ T.Λ) {qw : Ω}
    (hq : qw ^ (ν ^ 2) = T.cx (ν • w)) {f : T.M → Ω} (hf : SatisfiesTranslationLaw T ν f) :
    (NormalisedTranslation T ν w qw ^ ν) f =
      (T.cx (ν • w) ^ ν / (kp (T.χx (ν • w) w) ν * T.cx (ν • w))) • f := by
  funext X
  rw [Tw_pow T ν hw, hf X _ hw, χx_nsmul_right T hw, show ν * ν = ν ^ 2 by ring, hq]
  have h1 := characterPowerFactor_ne_zero (χx_ne T (ν • w) w) ν
  have h2 := χx_ne T (ν • w) X
  have h3 := thetaMultiplier_ne_zero₂ T (ν • w)
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

theorem s_sq {ν : ℕ} {w : T.M} (hw : ν • w ∈ T.Λ) :
    (T.cx (ν • w) ^ ν / (kp (T.χx (ν • w) w) ν * T.cx (ν • w))) ^ 2 = 1 := by
  have hk := kp_sq_mul_pow (T.χx (ν • w) w) ν
  have e1 : T.χx (ν • w) w ^ ν = T.cx (ν • w) ^ 2 := by
    rw [← χx_nsmul_right T hw, thetaMultiplier_sq hT hw]
  rw [e1, show ν ^ 2 = ν * ν by ring, pow_mul, e1] at hk
  have h1 := characterPowerFactor_ne_zero (χx_ne T (ν • w) w) ν
  have h3 := thetaMultiplier_ne_zero₂ T (ν • w)
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (mul_ne_zero h1 h3)), mul_pow, hk, ← pow_mul,
    ← pow_mul, mul_comm]

theorem Tw_order [CharP Ω p] (hp : p.Prime) {ν : ℕ} (hpν : ¬ p ∣ ν) {w : T.M} (hw : ν • w ∈ T.Λ)
    {qw : Ω} (hq : qw ^ (ν ^ 2) = T.cx (ν • w)) :
    ∃ N, 0 < N ∧ ¬ p ∣ N ∧ ∀ f, SatisfiesTranslationLaw T ν f → (NormalisedTranslation T ν w qw ^ N) f = f := by
  have hν0 : 0 < ν := Nat.pos_of_ne_zero (by rintro rfl; exact hpν (dvd_zero p))
  set s := T.cx (ν • w) ^ ν / (kp (T.χx (ν • w) w) ν * T.cx (ν • w)) with hs
  have hs2 := s_sq hT hw
  by_cases h1 : s = 1
  · refine ⟨ν, hν0, hpν, fun f hf => ?_⟩
    rw [Tw_pow_nu hw hq hf, ← hs, h1, one_smul]
  · have hm : s = -1 := by
      have : (s - 1) * (s + 1) = 0 := by linear_combination hs2
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (sub_eq_zero.mp h) h1
      · exact eq_neg_of_add_eq_zero_left h
    refine ⟨2 * ν, by omega, fun hd => ?_, fun f hf => ?_⟩
    · rcases (Nat.Prime.dvd_mul hp).mp hd with h2 | h2
      · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
        subst hp2
        apply h1
        have : (2 : Ω) = 0 := by exact_mod_cast CharP.cast_eq_zero Ω 2
        linear_combination hm - this
      · exact hpν h2
    · rw [show 2 * ν = ν * 2 by ring, pow_mul, sq, Module.End.mul_apply, Tw_pow_nu hw hq hf, map_smul,
        Tw_pow_nu hw hq hf, ← hs, smul_smul, hm]
      simp

end PadicSections.G.TranslationProjectors
