import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupOpenSubgroups.WildElementOrder
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.RayClassCharacters.LocalPowers
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OpenSubgroupsBoundedIndex
open LocalCorrespondence ArtinGaloisProofs.RayClassCharacter

theorem quot_finite (y : LF) {m : ℕ} (hm : m ≠ 0) : Finite (y.Kˣ ⧸ LocalPowerSubgroup y.v m) := by
  set U := LocalPowerSubgroup y.v m with hUdef
  have hU : IsOpen (U : Set y.Kˣ) := isOpen_localPowerSubgroup y.v hm
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ u : y.Kˣ, ‖(u : y.K) - 1‖ < ε → u ∈ U := by
    have h1 : (U : Set y.Kˣ) ∈ nhds (1 : y.Kˣ) := hU.mem_nhds U.one_mem
    rw [Units.isEmbedding_val₀.nhds_eq_comap, Filter.mem_comap] at h1
    obtain ⟨t, ht, hts⟩ := h1
    rw [Units.val_one] at ht
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 ht
    exact ⟨ε, hε, fun u hu => hts (hb (by rw [Metric.mem_ball, dist_eq_norm]; exact hu))⟩
  have hS : IsCompact (Metric.sphere (0 : y.K) 1) := isCompact_sphere 0 1
  obtain ⟨t, hts, htf, hcov⟩ := hS.finite_cover_balls hε
  have hne : ∀ z ∈ t, z ≠ 0 := fun z hz h => by
    have := hts hz; rw [h, mem_sphere_iff_norm, sub_zero, norm_zero] at this; exact zero_ne_one this
  have : Fintype t := htf.fintype
  set π : y.Kˣ := SymplecticTransfer.unif y.v with hπ
  let f : Fin m × t → y.Kˣ ⧸ U := fun a =>
    QuotientGroup.mk (π ^ (a.1 : ℕ) * Units.mk0 a.2.1 (hne a.2.1 a.2.2))
  have hsurj : Function.Surjective f := by
    intro c
    induction c using QuotientGroup.induction_on with
    | H u =>
    obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow (u.ne_zero)
    set n : ℤ := -k with hn
    set u0 : y.Kˣ := u * π ^ (-n) with hu0
    have hnu0 : ‖(u0 : y.K)‖ = 1 := by
      rw [hu0, Units.val_mul, norm_mul, hk, SymplecticTransfer.norm_unif_zpow, hn, neg_neg, ← zpow_add₀]
      · simp
      · exact (SymplecticTransfer.one_lt_residueCard₇ y.v).ne' ∘ fun h => by linarith [SymplecticTransfer.one_lt_residueCard₇ y.v]
    obtain ⟨z, hz, hzb⟩ : ∃ z ∈ t, (u0 : y.K) ∈ Metric.ball z ε := by
      have := hcov (show (u0 : y.K) ∈ Metric.sphere (0 : y.K) 1 by rw [mem_sphere_iff_norm, sub_zero]; exact hnu0)
      simpa using this
    have hz0 := hne z hz
    have hz1 : ‖z‖ = 1 := by have := hts hz; rwa [mem_sphere_iff_norm, sub_zero] at this
    set j : ℕ := (n % (m : ℤ)).toNat with hj
    set s : ℤ := n / m with hs
    have hnjs : n = j + m * s := by
      rw [hj, hs, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm))]
      have := Int.emod_add_mul_ediv n m
      linarith
    have hjm : j < m := by
      have := Int.emod_lt_of_pos n (show (0 : ℤ) < m by exact_mod_cast Nat.pos_of_ne_zero hm)
      omega
    refine ⟨(⟨j, hjm⟩, ⟨z, hz⟩), ?_⟩
    simp only [f]
    rw [QuotientGroup.eq]
    have hw : (Units.mk0 z hz0)⁻¹ * u0 ∈ U := by
      apply hball
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
        show z⁻¹ * (u0 : y.K) - 1 = z⁻¹ * ((u0 : y.K) - z) by field_simp, norm_mul, norm_inv, hz1, inv_one,
        one_mul, ← dist_eq_norm]
      exact hzb
    have hpm : (π ^ m) ^ s ∈ U := U.zpow_mem ⟨π, rfl⟩ s
    have h1 : π ^ (j : ℤ) * (π ^ m) ^ s * π ^ (-n) = 1 := by
      rw [← zpow_natCast π m, ← zpow_mul, ← zpow_add, ← zpow_add, show (j : ℤ) + m * s + -n = 0 by omega,
        zpow_zero]
    have hu : u = π ^ (j : ℤ) * (π ^ m) ^ s * u0 := by
      rw [hu0, mul_comm u, ← mul_assoc, h1, one_mul]
    rw [hu]
    have : (π ^ (j : ℕ) * Units.mk0 z hz0)⁻¹ * (π ^ (j : ℤ) * (π ^ m) ^ s * u0) =
        (π ^ m) ^ s * ((Units.mk0 z hz0)⁻¹ * u0) := by
      rw [zpow_natCast]; group; ac_rfl
    rw [this]
    exact U.mul_mem hpm hw
  exact Finite.of_surjective f hsurj

end ArtinGaloisProofs.OpenSubgroupsBoundedIndex
