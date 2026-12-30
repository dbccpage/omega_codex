import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverVanishing.LevelVanishing
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime] {r : ℕ} {k : FinitePadicSubfield l} {K : Type} [NormedCommRing K] {D : PolarGapData r (IntegerSubring₃ k)}

theorem eq_zero_of_log_eq_zero (hN1 : N1) (hN2 : N2) (hN3 : N3) (hL2 : L2) (hL3 : L3) (hW2 : W2) {ρ : ℝ} {f : ℕ} {R : Type}
    [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} (C : PolarGapLaurentChart D ℂ_[l] K) [Module ℚ_[l] (C.toCe.Z l)] (V : Cv P C) (x : C.toCe.Z l)
    (htor : ∀ n, ∃ δ < (1 : ℝ), ∀ y ∈ C.toCe.G 1, l ^ n • y = 0 → y ∈ C.toCe.G δ) (hlg : ∀ p, V.lg p x = 0) :
    x = 0 := by
  obtain ⟨K', _, C', ψ, L', hC'ι, hψ, hLo', hlgd⟩ := V.hat
  have hCι := V.md.1
  obtain ⟨hρ0, hρ1, hlρ, hlC, hlR, -⟩ := heightTwoPeriodRing_norm_bounds P
  have hl := (Fact.out : l.Prime)
  obtain ⟨w0, hw0h, hw01, -, hw0x⟩ := (mem_filtration_iff_normalForm C'.toCe 1 zero_le_one _).1 ((ψ x).1 0).2
  have hU0 : U1 (1 + w0) := by simpa [U1] using hw01
  have hw0x' : C'.toCe.at (ψ x) 0 = C'.toCe.cl (1 + w0) := hw0x
  have hLw : L' (C'.toCe.at (ψ x) 0) = 0 := by
    have hv : L' (C'.toCe.at (ψ x) 0) = C'.h (lo l (1 + w0)) := by rw [hw0x']; exact hLo' _ hU0
    apply laurent_ext_coeff C'.toLr
    intro j i
    simp only [map_zero, Pi.zero_apply]
    rcases le_or_gt 0 i with hi | hi
    · rw [hv]; exact ((C'.ft _).2.2.2.mp (splitting_h_h C' _)).1 j i hi
    · have h5 := hlgd (j, (-i - 1).toNat) x
      rw [hlg] at h5
      simp only [po] at h5
      have e : (-(((-i - 1).toNat : ℕ) + 1 : ℤ)) = i := by rw [Int.toNat_of_nonneg (by omega)]; ring
      rw [e] at h5
      exact h5.symm
  have hlk : (l : k.1) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hlt : (l : R) * P.al ((l : k.1)⁻¹) = 1 := by
    rw [← map_natCast P.al l, ← map_mul, mul_inv_cancel₀ hlk, map_one]
  have hnl : ∀ y : R, ‖(l : R) * y‖ = ‖y‖ / l := by
    intro y
    rw [← map_natCast P.al l, (P.cs _).2.2.1 y]
    have e : (((l : k.1) : ℂ_[l])) = (l : ℂ_[l]) := by push_cast; rfl
    rw [e, PadicSections.G.CyclotomicUniformizerNorm.norm_l]
    field_simp
  have hQl : C'.toCe.IsScaledPrimeInvertible l := ql_of_norm_natCast_mul hL3 C' hl _ hlt hnl
  obtain ⟨-, -, L3', hLo3, hb⟩ := hN3 l K' C'.toCe hQl
  obtain ⟨c, M, hc⟩ := hb ‖w0‖ hw01
  have hg : C'.toCe.at (ψ x) 0 ∈ C'.toCe.G ‖w0‖ := by
    rw [hw0x']; exact (mem_filtration_iff_normalForm C'.toCe _ (norm_nonneg _) _).2 ⟨w0, hw0h, hw01, le_rfl, rfl⟩
  have hlogValueEq : L3' (C'.toCe.at (ψ x) 0) = L' (C'.toCe.at (ψ x) 0) := by rw [hw0x', hLo3 _ hU0, hLo' _ hU0]
  have htor0 := ((hc _ hg).2) (by rw [hlogValueEq, hLw])
  set x₁ := (l ^ c) • x with hx₁
  have hx₁0 : C'.toCe.at (ψ x₁) 0 = 0 := by rw [hx₁, map_nsmul, at_nsmul_tower]; exact htor0
  suffices hx₁z : x₁ = 0 from eq_zero_of_prime_pow_smul_tower C.toCe x c hx₁z
  have hr : ∀ r, C.toCe.at ((⇑V.π.symm)^[r] x₁) 0 = 0 := fun r =>
    at_eq_zero_of_lift_iterate_eq_zero hN1 hL2 hW2 C V C' hC'ι ψ hψ _ r 0 (by rw [iterate_apply_iterate_symm]; exact hx₁0)
  have hq2 : 1 < l ^ (2 * f) := Nat.one_lt_pow (by have := P.ul.2.1; omega) hl.one_lt
  have hNq : IsApproximateHom (fun z : ℂ_[l] => z ^ l ^ (2 * f)) ρ := isApproximateHom_pow_prime_pow₂ hl hρ0.le hlρ
  have hall : ∀ n, C.toCe.at x₁ n ∈ C.toCe.G ρ := by
    intro n
    obtain ⟨δ, hδ1, hδ⟩ := htor n
    have ht1 : max δ 0 < 1 := max_lt hδ1 zero_lt_one
    obtain ⟨r, hr'⟩ := exists_pow_lt_of_lt_one hρ0 ht1
    have hx'n : C.toCe.at ((⇑V.π.symm)^[r] x₁) n ∈ C.toCe.G (max δ 0) := by
      have hmem : C.toCe.at ((⇑V.π.symm)^[r] x₁) n ∈ C.toCe.G 1 := (((⇑V.π.symm)^[r] x₁).1 n).2
      have h8 := hδ _ hmem (by rw [← at_zero_eq_pow_smul_at C.toCe _ n]; exact hr r)
      exact ce_filtration_mono C.toCe (le_max_left δ 0) h8
    have hit := at_frobenius_iterate_mem_max hq2.le C hρ0.le hρ1 (le_max_right _ _) ht1 hNq V.π.toLinearMap.toAddMonoidHom
      V.md.2.2.2.1 _ n hx'n r
    have hle : (max δ 0) ^ ((l ^ (2 * f)) ^ r) ≤ ρ :=
      (pow_le_pow_of_le_one (le_max_right _ _) ht1.le (Nat.lt_pow_self hq2).le).trans hr'.le
    rw [max_eq_right hle] at hit
    have e : (⇑V.π.toLinearMap.toAddMonoidHom)^[r] ((⇑V.π.symm)^[r] x₁) = x₁ := iterate_apply_iterate_symm V.π r x₁
    rwa [e] at hit
  exact compatibleSeq_eq_of_sub_mem_filtration hN2 C.toCe hl (ck_norm_prime_lt_one C) hρ0.le hρ1 x₁ 0 fun n => by
    rw [show C.toCe.at (0 : C.toCe.Z l) n = 0 from rfl, sub_zero]
    exact hall n

end PadicSections.G.LocalCurveModels
