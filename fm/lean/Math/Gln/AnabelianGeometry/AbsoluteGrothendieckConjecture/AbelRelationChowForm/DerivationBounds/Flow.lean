import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBounds.Averaging
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.X2
open Finset Polynomial AbsoluteGrothendieck.GaussFields.HyodoTheorem Filter Topology
noncomputable section

theorem norm_mul_derivation_le_of_iterate_bound {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [CharZero CC] [IsAlgClosed CC] {p : ℕ} [Fact p.Prime] (K L : Subfield CC) (D : CC → CC) (Λ : ℝ)
    (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (hKL : K ≤ L) (hKc : IsClosed (K : Set CC))
    (hdK : closure {s : CC | isAlgebraicOverSubfield K s} = Set.univ) (hLa : ∀ z ∈ L, isAlgebraicOverSubfield K z)
    (hDL : ∀ a ∈ L, D a ∈ L) (hadd : ∀ a ∈ L, ∀ b ∈ L, D (a + b) = D a + D b)
    (hmul : ∀ a ∈ L, ∀ b ∈ L, D (a * b) = a * D b + b * D a) (hΛ : 0 < Λ)
    (hK : ∀ a ∈ K, ∀ n : ℕ, ‖D^[n] a‖ ≤ Λ ^ n * ‖a‖)
    (hLb : ∀ z ∈ L, ∃ C : ℝ, ∀ n : ℕ, ‖D^[n] z‖ ≤ C * Λ ^ n)
    (t : CC) (hρ : ‖t‖ * Λ * p < 1) (z : CC) (hz : z ∈ L) : ‖t * D z‖ ≤ ‖z‖ := by
  have hpp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) ≤ p := by exact_mod_cast hpp.pos.le
  obtain ⟨C, hC⟩ := hLb z hz
  by_contra hlt
  push Not at hlt
  have hpos : 0 < ‖t * D z‖ := lt_of_le_of_lt (norm_nonneg z) hlt
  have hρ0 : 0 ≤ ‖t‖ * Λ * p := by positivity
  have htend : Tendsto (fun n : ℕ => C * (‖t‖ * Λ * p) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ).const_mul C
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hpos))
  set m := p * (N + 1) + 1 with hmdef
  have hp2 : 2 ≤ p := hpp.two_le
  have hm : 2 ≤ m := by
    have := Nat.le_mul_of_pos_right p (by omega : 0 < N + 1); omega
  have hpm : ¬ p ∣ m := fun h => by
    have h1 := (Nat.dvd_add_right (dvd_mul_right p (N + 1))).mp h
    exact hpp.one_lt.ne' (Nat.dvd_one.mp h1)
  have : NeZero (m : CC) := ⟨by exact_mod_cast (by omega : m ≠ 0)⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (cyclotomic m CC) (degree_cyclotomic_pos m CC (lt_of_lt_of_le (by norm_num) hm)).ne'
  have hζp : IsPrimitiveRoot ζ m := (isRoot_cyclotomic_iff).mp hζ
  have h := x2_avg K L D Λ hp hKL hKc hdK hLa hDL hadd hmul hΛ hK hLb t hρ z hz C hC m hm hpm ζ hζp
  have hmN : N ≤ m + 1 := by
    have := Nat.le_mul_of_pos_left (N + 1) hpp.pos; omega
  have h2 := hN (m + 1) hmN
  exact absurd h (not_le.mpr (max_lt hlt h2))

theorem x2_flow (p : ℕ) [Fact p.Prime] : DerivationBoundAlgebraicExt p := by
  intro CC _ _ _ _ _ K L D Λ hp hKL hKc hdK hLa hDL hadd hmul hΛ hK hLb z hz
  have hpp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  set a : ℝ := ((p : ℝ) ^ 2 * Λ)⁻¹ with hadef
  have ha : 0 < a := by positivity
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow ha hp1
  set t : CC := ((p : CC) ^ (n + 1))⁻¹ with htdef
  have ht : ‖t‖ = (p : ℝ) ^ (n + 1) := by rw [htdef, norm_inv, norm_zpow, hp, inv_zpow, inv_inv]
  have hρ : ‖t‖ * Λ * p < 1 := by
    rw [ht]
    calc (p : ℝ) ^ (n + 1) * Λ * p = (p : ℝ) ^ n * ((p : ℝ) ^ 2 * Λ) := by
          rw [zpow_add_one₀ hp0.ne']; ring
      _ < a * ((p : ℝ) ^ 2 * Λ) := mul_lt_mul_of_pos_right hn1 (by positivity)
      _ = 1 := by rw [hadef]; exact inv_mul_cancel₀ (by positivity)
  have key := norm_mul_derivation_le_of_iterate_bound K L D Λ hp hKL hKc hdK hLa hDL hadd hmul hΛ hK hLb t hρ z hz
  rw [norm_mul] at key
  have hta : a ≤ ‖t‖ := by rw [ht]; exact hn2
  have h1 : a * ‖D z‖ ≤ ‖z‖ := (mul_le_mul_of_nonneg_right hta (norm_nonneg _)).trans key
  calc ‖D z‖ = a⁻¹ * (a * ‖D z‖) := by field_simp
    _ ≤ a⁻¹ * ‖z‖ := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (p : ℝ) ^ 2 * Λ * ‖z‖ := by rw [hadef, inv_inv]

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.X2
