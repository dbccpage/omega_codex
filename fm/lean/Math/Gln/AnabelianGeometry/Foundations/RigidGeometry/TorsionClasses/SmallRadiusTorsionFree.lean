import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TorsionClasses.Generation
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem norm_prime_eq_inv_padicComplex (l : ℕ) [Fact l.Prime] : ‖(l : ℂ_[l])‖ = (l : ℝ)⁻¹ := by
  have h := PadicComplex.norm_extends' (p := l) (l : ℚ_[l])
  rw [show ((l : ℚ_[l]) : ℂ_[l]) = (l : ℂ_[l]) by simp] at h
  rw [h, Padic.norm_p]

theorem norm_prime_mul_eq_div {l r : ℕ} [Fact l.Prime] {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D ℂ_[l] K) (z : K) : ‖(l : K) * z‖ = ‖z‖ / l := by
  have hl : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hco : ∀ j i, C.co ((l : K) * z) j i = (l : ℂ_[l]) * C.co z j i := by
    intro j i
    rw [← nsmul_eq_mul, map_nsmul]
    simp [nsmul_eq_mul]
  have key : ∀ ρ ≥ (0 : ℝ), ‖(l : K) * z‖ ≤ ρ ↔ ‖z‖ / l ≤ ρ := by
    intro ρ hρ
    rw [C.nr _ ρ hρ, div_le_iff₀ hl, C.nr _ _ (by positivity)]
    simp only [hco, norm_mul, norm_prime_eq_inv_padicComplex]
    refine forall_congr' fun j => forall_congr' fun i => ?_
    rw [inv_mul_le_iff₀ hl, mul_comm]
  exact le_antisymm ((key _ (by positivity)).2 le_rfl) ((key _ (norm_nonneg _)).1 le_rfl)

theorem smallRadius_eq_zero_of_prime_nsmul_eq_zero (hN1 : N1) {l r : ℕ} [Fact l.Prime] {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D ℂ_[l] K) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ * (l : ℝ) ^ 2 ≤ 1) (y : C.toCe.Q) (hy : y ∈ C.toCe.G ρ)
    (h0 : l • y = 0) : y = 0 := by
  have : IsUltrametricDist K := C.toCe.um.1
  have h1 : ‖(1 : K)‖ ≤ 1 := C.toCe.um.2.2.1
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
  obtain ⟨hinv, hmul, hG⟩ := hN1 K C.toCe
  obtain ⟨hGs, -⟩ := hG ρ hρ0
  obtain ⟨z, hhz, hz1, hzρ, rfl⟩ := (hGs y).1 hy
  have unit_of : ∀ u : K, U1 u → IsUnit u := fun u hu => by
    obtain ⟨v, -, huv, -⟩ := hinv u hu
    exact ⟨⟨u, v, huv, by rw [mul_comm]; exact huv⟩, rfl⟩
  have cl1 : C.toCe.cl 1 = 0 := by
    have := (hmul 1 1 isUnit_one isUnit_one).1
    rw [mul_one] at this
    exact left_eq_add.mp this
  have hU : U1 (1 + z) := by simp only [U1, add_sub_cancel_left]; exact hz1
  have hlz : ‖(l : K) * z‖ = ‖z‖ / l := norm_prime_mul_eq_div C z
  have hlz1 : ‖(l : K) * z‖ < 1 := by
    rw [hlz, div_lt_one (by linarith)]; linarith
  have hW : U1 (1 + (l : K) * z) := by simp only [U1, add_sub_cancel_left]; exact hlz1
  obtain ⟨v, hv1, hwv, -⟩ := hinv _ hW
  have clpow : ∀ n : ℕ, C.toCe.cl ((1 + z) ^ n) = n • C.toCe.cl (1 + z) := by
    intro n
    induction n with
    | zero => simp [cl1]
    | succ n ih => rw [pow_succ, (hmul _ _ ((unit_of _ hU).pow n) (unit_of _ hU)).1, ih, succ_nsmul]
  obtain ⟨q, hq, hexp⟩ := exists_one_add_pow_eq_quadratic_remainder₂ h1 z hz1.le l
  have he1 : (1 + z) ^ l * v - 1 = z * z * q * v := by
    have : (1 + z) ^ l * v - 1 = ((1 + z) ^ l - (1 + (l : K) * z)) * v := by linear_combination hwv
    rw [this, hexp]; ring
  have hvn : ‖v‖ ≤ 1 := by
    have : v = 1 + (v - 1) := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (hv1.trans (by simp only [add_sub_cancel_left]; exact hlz1.le)))
  have hes : ‖(1 + z) ^ l * v - 1‖ ≤ ‖z‖ ^ 2 := by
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
  have hUe : U1 ((1 + z) ^ l * v) := lt_of_le_of_lt hes hs2
  have ecl : C.toCe.cl ((1 + z) ^ l * v) ∈ C.toCe.G (‖z‖ ^ 2) :=
    AddSubgroup.subset_closure ⟨_, ⟨hUe, hes⟩, rfl⟩
  have hdec : (1 + z) ^ l = (1 + (l : K) * z) * ((1 + z) ^ l * v) := by
    linear_combination (-(1 + z) ^ l) * hwv
  have hwcl : C.toCe.cl (1 + (l : K) * z) = -C.toCe.cl ((1 + z) ^ l * v) := by
    have := (hmul _ _ (unit_of _ hW) (unit_of _ hUe)).1
    rw [← hdec, clpow l, h0] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have hmemw : C.toCe.cl (1 + (l : K) * z) - C.toCe.cl (1 + 0) ∈ C.toCe.G (‖z‖ ^ 2) := by
    rw [add_zero, cl1, sub_zero, hwcl]; exact neg_mem ecl
  have hh : C.toCe.h ((l : K) * z) = (l : K) * z := by rw [← nsmul_eq_mul, map_nsmul, hhz]
  have h00 : ‖(0 : K)‖ < 1 := by rw [norm_zero]; exact zero_lt_one
  have hfin := ((hG (‖z‖ ^ 2) (sq_nonneg _)).2 _ 0 hh (map_zero _) hlz1 h00).1 hmemw
  rw [sub_zero, hlz] at hfin
  have hs0 : ‖z‖ = 0 := by
    by_contra hne
    have pos := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hne)
    have hl0 : (0 : ℝ) < l := by linarith
    have a1 : 1 ≤ ‖z‖ * l := by
      have := (div_le_iff₀ hl0).1 hfin
      have e : ‖z‖ ^ 2 * l = ‖z‖ * (‖z‖ * l) := by ring
      rw [e] at this
      by_contra hlt
      rw [not_le] at hlt
      have : ‖z‖ * (‖z‖ * l) < ‖z‖ * 1 := mul_lt_mul_of_pos_left hlt pos
      linarith
    have a2 : ‖z‖ * l ^ 2 ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hzρ (by positivity)) hρ
    nlinarith
  rw [norm_eq_zero.1 hs0, add_zero, cl1]

theorem smallRadius_eq_zero_of_prime_pow_nsmul_eq_zero (hN1 : N1) {l r : ℕ} [Fact l.Prime] {O K : Type} [NormedCommRing O] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D ℂ_[l] K) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ * (l : ℝ) ^ 2 ≤ 1) :
    ∀ (m : ℕ) (y : C.toCe.Q), y ∈ C.toCe.G ρ → l ^ m • y = 0 → y = 0 := by
  intro m
  induction m with
  | zero => intro y _ h; simpa using h
  | succ m ih =>
    intro y hy h
    have h' : l • (l ^ m • y) = 0 := by rw [← mul_nsmul', ← pow_succ']; exact h
    exact ih y hy (smallRadius_eq_zero_of_prime_nsmul_eq_zero hN1 C hρ0 hρ _ (AddSubgroup.nsmul_mem _ hy _) h')

end PadicSections.G.LocalCurveModels
