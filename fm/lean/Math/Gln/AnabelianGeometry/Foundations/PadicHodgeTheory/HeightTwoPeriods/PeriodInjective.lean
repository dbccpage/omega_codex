import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverVanishing.LevelVanishing
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.HeightTwoPeriods.Statements
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.HeightTwoPeriods.FrobeniusScalar
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

section H
variable {K : Type} [NormedCommRing K]

theorem at_zsmul_tower (C : Ce K) {l : ℕ} (y : C.Z l) (c : ℤ) (n : ℕ) : C.at (c • y) n = c • C.at y n := rfl

theorem tower_eq_zero_of_forall_at (C : Ce K) {l : ℕ} (x : C.Z l) (h : ∀ n, C.at x n = 0) : x = 0 := by
  apply Subtype.ext
  funext n
  apply Subtype.ext
  exact h n

theorem at_pow_smul_eq_zero_of_at_zero (C : Ce K) {l : ℕ} (w : C.Z l) (e : ℤ) (f n : ℕ) (hfn : n ≤ f * n) (h0 : C.at w 0 = 0) :
    C.at (((e * l) ^ f) ^ n • w) n = 0 := by
  have e2 : ((e * (l : ℤ)) ^ f) ^ n = (e ^ f) ^ n * ((l : ℤ) ^ (f * n - n) * ((l ^ n : ℕ) : ℤ)) := by
    have h1 : (l : ℤ) ^ (f * n - n) * (l : ℤ) ^ n = (l : ℤ) ^ (f * n) := by rw [← pow_add, Nat.sub_add_cancel hfn]
    rw [Nat.cast_pow, h1, ← pow_mul, ← pow_mul, mul_pow]
  rw [at_zsmul_tower, e2, mul_smul, mul_smul, natCast_zsmul]
  have e3 : (l ^ n) • C.at w n = C.at w 0 := by
    rw [at_eq_pow_smul_at_add C w 0 n, zero_add]
  rw [e3, h0, smul_zero, smul_zero]

end H

variable {l : ℕ} [Fact l.Prime] {r : ℕ} {k : FinitePadicSubfield l} {K R K' : Type} [NormedCommRing K] [NormedCommRing R]
  [NormedCommRing K'] {D : PolarGapData r (IntegerSubring₃ k)}

theorem exists_pow_smul_at_zero_of_polar_log_zero (hN3 : N3) (hL3 : L3) {ρ : ℝ} {f : ℕ} (P : HeightTwoPeriodRing k ρ f R) (C : PolarGapLaurentChart D ℂ_[l] K)
    (C' : PolarGapLaurentChart D R K') (ψ : C.toCe.Z l →+ C'.toCe.Z l) (L' : C'.toCe.Q → K') (hLo' : C'.toCe.Lo l L')
    (x : C.toCe.Z l) (hz : ∀ p, po (C'.co (L' (C'.toCe.at (ψ x) 0))) p = 0) :
    ∃ c : ℕ, C'.toCe.at (ψ ((l ^ c) • x)) 0 = 0 := by
  have hl := (Fact.out : l.Prime)
  obtain ⟨w0, hw0h, hw01, -, hw0x⟩ := (mem_filtration_iff_normalForm C'.toCe 1 zero_le_one _).1 ((ψ x).1 0).2
  have hw0x' : C'.toCe.at (ψ x) 0 = C'.toCe.cl (1 + w0) := hw0x
  have hU0 : U1 (1 + w0) := by simpa [U1] using hw01
  have hLw : L' (C'.toCe.at (ψ x) 0) = 0 := by
    have hv : L' (C'.toCe.at (ψ x) 0) = C'.h (lo l (1 + w0)) := by rw [hw0x']; exact hLo' _ hU0
    apply laurent_ext_coeff C'.toLr
    intro j i
    simp only [map_zero, Pi.zero_apply]
    rcases le_or_gt 0 i with hi | hi
    · rw [hv]; exact ((C'.ft _).2.2.2.mp (splitting_h_h C' _)).1 j i hi
    · have h5 := hz (j, (-i - 1).toNat)
      simp only [po] at h5
      have e : (-(((-i - 1).toNat : ℕ) + 1 : ℤ)) = i := by rw [Int.toNat_of_nonneg (by omega)]; ring
      rw [e] at h5
      exact h5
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
  have hlogValueEq : L3' (C'.toCe.at (ψ x) 0) = L' (C'.toCe.at (ψ x) 0) := by
    rw [hw0x', hLo3 _ hU0, hLo' _ hU0]
  refine ⟨c, ?_⟩
  rw [map_nsmul, at_nsmul_tower]
  exact (hc _ hg).2 (by rw [hlogValueEq, hLw])

theorem originPeriodInjective_holds (hN1 : N1) (hN3 : N3) (hL2 : L2) (hL3 : L3) (hW2 : W2) : OriginPeriodInjective := by
  intro l f _ k ρ R K _ _ P D C _ V lam ε hΓ _ _ _ hLf x hx
  have hπ := cover_frobenius_eq_scalar hN1 hW2 C V ε hLf
  obtain ⟨K', _, C', ψ, L', hC'ι, hψ, hLo', hlgd⟩ := V.hat
  have hz : ∀ p, po (C'.co (L' (C'.toCe.at (ψ x) 0))) p = 0 := by
    intro p
    by_cases hp : p = (0, 0)
    · rw [hp, ← hlgd]; exact hx
    obtain ⟨w0, -, hw01, -, hw0x⟩ := (mem_filtration_iff_normalForm C'.toCe 1 zero_le_one _).1 ((ψ x).1 0).2
    have hw0x' : C'.toCe.at (ψ x) 0 = C'.toCe.cl (1 + w0) := hw0x
    rw [hw0x', hLo' _ (by simpa [U1] using hw01)]
    exact ((C'.ft _).2.2.2.mp (splitting_h_h C' _)).2 p (by rw [hΓ]; simpa using hp)
  obtain ⟨c, hc⟩ := exists_pow_smul_at_zero_of_polar_log_zero hN3 hL3 P C C' ψ L' hLo' x hz
  apply eq_zero_of_prime_pow_smul_tower C.toCe x c
  have hf : 0 < f := P.ul.2.1
  have hpow : ∀ m (y : C.toCe.Z l), (⇑V.π)^[m] y = (((ε : ℤ) * l) ^ f) ^ m • y := by
    intro m
    induction m with
    | zero => intro y; simp
    | succ m ih => intro y; rw [Function.iterate_succ_apply', ih, hπ, smul_smul, ← pow_succ']
  apply tower_eq_zero_of_forall_at C.toCe
  intro n
  apply at_eq_zero_of_lift_iterate_eq_zero hN1 hL2 hW2 C V C' hC'ι ψ hψ _ n n
  rw [hpow, map_zsmul]
  exact at_pow_smul_eq_zero_of_at_zero C'.toCe _ _ f n (Nat.le_mul_of_pos_left n hf) hc

end PadicSections.G.LocalCurveModels
