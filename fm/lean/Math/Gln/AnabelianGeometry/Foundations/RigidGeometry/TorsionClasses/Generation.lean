import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TorsionClasses.Statement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem padicComplex_norm_natCast_of_not_dvd₃ {l : ℕ} [Fact l.Prime] (p : ℕ) (hp : ¬ l ∣ p) : ‖(p : ℂ_[l])‖ = 1 := by
  have h := PadicComplex.norm_extends' (p := l) (p : ℚ_[l])
  rw [show ((p : ℚ_[l]) : ℂ_[l]) = (p : ℂ_[l]) by simp] at h
  rw [h, Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hp

theorem norm_nsmul_of_not_dvd {l r : ℕ} [Fact l.Prime] {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D ℂ_[l] K) (p : ℕ) (hp : ¬ l ∣ p) (z : K) : ‖p • z‖ = ‖z‖ := by
  have key : ∀ ρ ≥ (0 : ℝ), ‖p • z‖ ≤ ρ ↔ ‖z‖ ≤ ρ := by
    intro ρ hρ
    rw [C.nr _ ρ hρ, C.nr _ ρ hρ]
    have : ∀ j i, C.co (p • z) j i = (p : ℂ_[l]) * C.co z j i := by
      intro j i
      rw [map_nsmul]
      simp [nsmul_eq_mul]
    simp only [this, norm_mul, padicComplex_norm_natCast_of_not_dvd₃ p hp, one_mul]
  exact le_antisymm ((key _ (norm_nonneg _)).2 le_rfl) ((key _ (norm_nonneg _)).1 le_rfl)

theorem ultrametric_norm_natCast_le_one₄ {K : Type} [NormedCommRing K] [IsUltrametricDist K] (h1 : ‖(1 : K)‖ ≤ 1) (n : ℕ) :
    ‖(n : K)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih h1)

theorem exists_one_add_pow_eq_quadratic_remainder₂ {K : Type} [NormedCommRing K] [IsUltrametricDist K] (h1 : ‖(1 : K)‖ ≤ 1) (z : K)
    (hz : ‖z‖ ≤ 1) (n : ℕ) : ∃ q : K, ‖q‖ ≤ 1 ∧ (1 + z) ^ n = 1 + (n : K) * z + z * z * q := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq, he⟩ := ih
    refine ⟨q + n + z * q, ?_, ?_⟩
    · have hzq : ‖z * q‖ ≤ 1 := (norm_mul_le _ _).trans (mul_le_one₀ hz (norm_nonneg _) hq)
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le hq (ultrametric_norm_natCast_le_one₄ h1 n))) hzq)
    · rw [pow_succ, he]; push_cast; ring

theorem radiusOne_eq_zero_of_coprime_nsmul_eq_zero (hN1 : N1) {l r : ℕ} [Fact l.Prime] {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D ℂ_[l] K) (p : ℕ) (hp : ¬ l ∣ p) (y : C.toCe.Q) (hy : y ∈ C.toCe.G 1) (h0 : p • y = 0) : y = 0 := by
  have : IsUltrametricDist K := C.toCe.um.1
  have h1 : ‖(1 : K)‖ ≤ 1 := C.toCe.um.2.2.1
  obtain ⟨hinv, hmul, hG⟩ := hN1 K C.toCe
  obtain ⟨hGs, -⟩ := hG 1 zero_le_one
  obtain ⟨z, hhz, hz1, -, rfl⟩ := (hGs y).1 hy
  have unit_of : ∀ u : K, U1 u → IsUnit u := fun u hu => by
    obtain ⟨v, -, huv, -⟩ := hinv u hu
    exact ⟨⟨u, v, huv, by rw [mul_comm]; exact huv⟩, rfl⟩
  have cl1 : C.toCe.cl 1 = 0 := by
    have := (hmul 1 1 isUnit_one isUnit_one).1
    rw [mul_one] at this
    exact left_eq_add.mp this
  have hU : U1 (1 + z) := by simp only [U1, add_sub_cancel_left]; exact hz1
  have hpz : ‖(p : K) * z‖ = ‖z‖ := by rw [← nsmul_eq_mul]; exact norm_nsmul_of_not_dvd C p hp z
  have hW : U1 (1 + (p : K) * z) := by simp only [U1, add_sub_cancel_left, hpz]; exact hz1
  obtain ⟨v, hv1, hwv, -⟩ := hinv _ hW
  have clpow : ∀ n : ℕ, C.toCe.cl ((1 + z) ^ n) = n • C.toCe.cl (1 + z) := by
    intro n
    induction n with
    | zero => simp [cl1]
    | succ n ih => rw [pow_succ, (hmul _ _ ((unit_of _ hU).pow n) (unit_of _ hU)).1, ih, succ_nsmul]
  obtain ⟨q, hq, hexp⟩ := exists_one_add_pow_eq_quadratic_remainder₂ h1 z hz1.le p
  have he1 : (1 + z) ^ p * v - 1 = z * z * q * v := by
    have : (1 + z) ^ p * v - 1 = ((1 + z) ^ p - (1 + (p : K) * z)) * v := by linear_combination hwv
    rw [this, hexp]; ring
  have hvn : ‖v‖ ≤ 1 := by
    have : v = 1 + (v - 1) := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (hv1.trans (by simp only [add_sub_cancel_left, hpz]; exact hz1.le)))
  have hes : ‖(1 + z) ^ p * v - 1‖ ≤ ‖z‖ ^ 2 := by
    rw [he1]
    calc ‖z * z * q * v‖ ≤ ‖z * z * q‖ * ‖v‖ := norm_mul_le _ _
      _ ≤ ‖z * z * q‖ * 1 := mul_le_mul_of_nonneg_left hvn (norm_nonneg _)
      _ = ‖z * z * q‖ := mul_one _
      _ ≤ ‖z * z‖ * ‖q‖ := norm_mul_le _ _
      _ ≤ ‖z * z‖ * 1 := mul_le_mul_of_nonneg_left hq (norm_nonneg _)
      _ = ‖z * z‖ := mul_one _
      _ ≤ ‖z‖ * ‖z‖ := norm_mul_le _ _
      _ = ‖z‖ ^ 2 := (sq _).symm
  have hs2 : ‖z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hz1 two_ne_zero
  have hUe : U1 ((1 + z) ^ p * v) := lt_of_le_of_lt hes hs2
  have ecl : C.toCe.cl ((1 + z) ^ p * v) ∈ C.toCe.G (‖z‖ ^ 2) :=
    AddSubgroup.subset_closure ⟨_, ⟨hUe, hes⟩, rfl⟩
  have hdec : (1 + z) ^ p = (1 + (p : K) * z) * ((1 + z) ^ p * v) := by
    linear_combination (-(1 + z) ^ p) * hwv
  have hwcl : C.toCe.cl (1 + (p : K) * z) = -C.toCe.cl ((1 + z) ^ p * v) := by
    have := (hmul _ _ (unit_of _ hW) (unit_of _ hUe)).1
    rw [← hdec, clpow p, h0] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have hmemw : C.toCe.cl (1 + (p : K) * z) - C.toCe.cl (1 + 0) ∈ C.toCe.G (‖z‖ ^ 2) := by
    rw [add_zero, cl1, sub_zero, hwcl]; exact neg_mem ecl
  have hh : C.toCe.h ((p : K) * z) = (p : K) * z := by rw [← nsmul_eq_mul, map_nsmul, hhz]
  have h00 : ‖(0 : K)‖ < 1 := by rw [norm_zero]; exact zero_lt_one
  have := ((hG (‖z‖ ^ 2) (sq_nonneg _)).2 _ 0 hh (map_zero _) (hpz ▸ hz1) h00).1 hmemw
  rw [sub_zero, hpz] at this
  have hs0 : ‖z‖ = 0 := by
    by_contra hne
    have pos := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hne)
    have : ‖z‖ ^ 2 < ‖z‖ := by rw [sq]; exact mul_lt_of_lt_one_left pos hz1
    linarith
  rw [norm_eq_zero.1 hs0, add_zero, cl1]

theorem torsionClassesCoprimeVanishing_holds (hN1 : N1) : TorsionClassesCoprimeVanishing := by
  intro l _ Ω κ F _ _ _ _ b M k r D K _ τ C X p hp y hy h0
  exact radiusOne_eq_zero_of_coprime_nsmul_eq_zero hN1 C p hp y hy h0

end PadicSections.G.LocalCurveModels
