import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.ChainMap

noncomputable section
open Classical

namespace PadicSections.G.ArtinSchreierPicard

variable {l : ℕ} [hl : Fact l.Prime]

theorem exists_pow_mul_norm_le_one_forall {w : ℕ} (v : Fin w → ℚ_[l]) : ∃ R : ℕ, ∀ i, ‖(l : ℚ_[l]) ^ R * v i‖ ≤ 1 := by
  choose r0 hr0 using fun i => exists_pow_mul_norm_le_one (v i)
  refine ⟨∑ i, r0 i, fun i => ?_⟩
  have hle : r0 i ≤ ∑ j, r0 j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, norm_mul, padic_norm_prime_pow₂]
  have h1 : ((l : ℝ) ^ (∑ j, r0 j - r0 i))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (one_lt_prime_real₂ (l := l)).le)
  exact mul_le_one₀ h1 (norm_nonneg _) (hr0 i)

theorem exists_padic_hom_onto_primary_torsion {A : Type} [AddCommGroup A] (hfin : Finite {x : A // l • x = 0})
    (hdiv : ∀ (x : A) (r : ℕ), l ^ r • x = 0 → ∃ y, l • y = x) :
    ∃ (w : ℕ) (b : (Fin w → ℚ_[l]) →+ A), (∀ v, b v = 0 ↔ ∀ i, ‖v i‖ ≤ 1) ∧
      ∀ (x : A) (r : ℕ), l ^ r • x = 0 → ∃ v, b v = x := by
  obtain ⟨w, e, he, hsp, hind⟩ := exists_basis_prime_torsion hfin
  have hβadd : ∀ i c c', chainCoordinateMap l e i (c + c') = chainCoordinateMap l e i c + chainCoordinateMap l e i c' :=
    fun i c c' => chainCoordinateMap_eq hdiv he i _ _ (isChainImage_add hdiv he i c c' _ _
      (chainCoordinateMap_spec hdiv he i c) (chainCoordinateMap_spec hdiv he i c'))
  have hβ0 : ∀ i c, ‖c‖ ≤ 1 → chainCoordinateMap l e i c = 0 :=
    fun i c hc => chainCoordinateMap_eq hdiv he i c 0 (isChainImage_zero hdiv he i c hc)
  let b : (Fin w → ℚ_[l]) →+ A :=
    { toFun := fun v => ∑ i, chainCoordinateMap l e i (v i)
      map_zero' := Finset.sum_eq_zero fun i _ => hβ0 i 0 (by simp)
      map_add' := fun v v' => by
        simp only [Pi.add_apply, hβadd, Finset.sum_add_distrib] }
  have hb : ∀ v, b v = ∑ i, chainCoordinateMap l e i (v i) := fun v => rfl
  refine ⟨w, b, fun v => ⟨fun h => ?_, fun h => ?_⟩, fun x r hx => ?_⟩
  · obtain ⟨R, hR⟩ := exists_pow_mul_norm_le_one_forall v
    choose n hn using fun i => exists_nat_norm_sub_le_inv_pow _ (hR i) R
    have hβ : ∀ i, chainCoordinateMap l e i (v i) = ((n i : ℕ) : ℤ) • torsionChain l e R i :=
      fun i => chainCoordinateMap_eq hdiv he i _ _ ⟨R, n i, by simpa using hn i, rfl⟩
    rw [hb] at h
    simp only [hβ] at h
    have hd := pow_dvd_of_sum_smul_torsionChain_eq_zero hdiv he hind R _ h
    intro i
    have h1 : ‖((((n i : ℕ) : ℤ)) : ℚ_[l])‖ ≤ ((l : ℝ) ^ R)⁻¹ := by
      rw [← zpow_natCast, ← zpow_neg]
      exact (Padic.norm_int_le_pow_iff_dvd _ _).2 (by simpa using hd i)
    have h2 : ‖(l : ℚ_[l]) ^ R * v i‖ ≤ ((l : ℝ) ^ R)⁻¹ := by
      have e1 : (l : ℚ_[l]) ^ R * v i = ((l : ℚ_[l]) ^ R * v i - (n i : ℚ_[l])) + (((n i : ℕ) : ℤ) : ℚ_[l]) := by
        push_cast; ring
      rw [e1]; exact (padic_norm_add_le_max _ _).trans (max_le (hn i) h1)
    rw [norm_mul, padic_norm_prime_pow₂] at h2
    have h0 : (0:ℝ) < ((l:ℝ)^R)⁻¹ := inv_pos.2 (pow_pos (by linarith [one_lt_prime_real₂ (l := l)]) R)
    nlinarith [norm_nonneg (v i)]
  · rw [hb]; exact Finset.sum_eq_zero fun i _ => hβ0 i _ (h i)
  · obtain ⟨n, hn⟩ := exists_eq_sum_smul_torsionChain hdiv he hsp r x hx
    refine ⟨fun i => (n i : ℚ_[l]) * ((l : ℚ_[l]) ^ r)⁻¹, ?_⟩
    rw [hb, hn]
    refine Finset.sum_congr rfl fun i _ => chainCoordinateMap_eq hdiv he i _ _ ⟨r, n i, ?_, rfl⟩
    have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast hl.out.ne_zero
    have e1 : (l : ℚ_[l]) ^ r * ((n i : ℚ_[l]) * ((l : ℚ_[l]) ^ r)⁻¹) - (n i : ℚ_[l]) = 0 := by
      field_simp; ring
    rw [e1, norm_zero]; positivity

end PadicSections.G.ArtinSchreierPicard
