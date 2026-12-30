import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Jets.Norm

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}
theorem exists_local_basis_expansion (h : Std Φ K l) (X : Tow Φ K N) {t s₀ d C₁ : ℕ} (B : X.Frame t s₀) (z : Φ.T) (hz : Φ.fld z ≤ K) (H : ∀ φ, LiesOverAndFixes X z φ → φ B.h ≠ 0)
    (hb : ∀ s (f : X.S), f.1 ∈ RegK Φ K → X.HasIntegralSize s f → ∃ P : Fin d → MvPolynomial (Fin n) K,
      ∀ τ, (bd Φ ^ (s + C₁) * f.1) τ = ∑ i, MvPolynomial.aeval (Φ.y τ) (P i) * Φ.a τ ^ (i : ℕ)) (c : ℕ) {f} (hf : f ∈ TowerJetSubring X) :
    ∃ q : MvPolynomial (Fin n) K, MvPolynomial.aeval (Φ.y z) q ≠ 0 ∧ ∃ p : X.G × Fin d → MvPolynomial (Fin n) K, ∀ τ : Φ.T,
      MvPolynomial.aeval (Φ.y τ) q * f τ = ∑ a, MvPolynomial.aeval (Φ.y τ) (p a) * (bd Φ ^ c * (B.b a.1).1 * fun τ : Φ.T => Φ.a τ ^ (a.2 : ℕ)) τ := by
  obtain ⟨m, hm0, hmf⟩ := exists_nat_mul_mem_towerRing h X hf
  obtain ⟨q₀, hq₀z, f', hf'⟩ := exists_mul_eq_nonvanishing_polynomial h X z hz B.h H
  obtain ⟨F, hF⟩ : ∃ F : X.S, F.1 = f'.1 * ((m : BaseFunction Φ) * f) := ⟨f' * ⟨_, hmf⟩, rfl⟩
  obtain ⟨s', hs'⟩ := sz_int h (X.int F.1 F.2)
  have hP0 : ∀ a, ∃ P : Fin d → MvPolynomial (Fin n) K, ∀ τ, (bd Φ ^ (s' + s₀ + C₁) * (B.co F a).1) τ =
      ∑ i, MvPolynomial.aeval (Φ.y τ) (P i) * Φ.a τ ^ (i : ℕ) :=
    fun a => hb (s' + s₀) (B.co F a) (B.mem F a) (B.sz s' F a (hs' N X F.2))
  choose P hP using hP0
  obtain ⟨qb, hqb⟩ := MumfordTateTateForms.LU.bd_pol h
  refine ⟨(m : MvPolynomial (Fin n) K) * q₀ * qb ^ (s' + s₀ + C₁ + c), ?_, fun a => P a.1 a.2, fun τ => ?_⟩
  · rw [map_mul, map_mul, map_pow, map_natCast, ← hqb z]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hm0) hq₀z) (pow_ne_zero _ (bd_ne h.fam z))
  · have hsum : B.h.1 τ * (f'.1 τ * ((m : ℂ) * f τ)) = ∑ a, (B.co F a).1 τ * (B.b a).1 τ := by
      have e := congrArg (fun x : X.S => x.1 τ) (B.sum F)
      simp only [Subring.coe_mul, AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, Pi.mul_apply, hF,
        Pi.natCast_apply] at e
      exact e
    have hq : MvPolynomial.aeval (Φ.y τ) q₀ = B.h.1 τ * f'.1 τ := (hf' τ).symm
    rw [map_mul, map_mul, map_pow, map_natCast, ← hqb τ, hq, Fintype.sum_prod_type]
    have hR : ∀ a : X.G, ∑ i : Fin d, MvPolynomial.aeval (Φ.y τ) (P a i) *
        (bd Φ ^ c * (B.b a).1 * fun τ : Φ.T => Φ.a τ ^ (i : ℕ)) τ
        = bd Φ τ ^ c * (B.b a).1 τ * (bd Φ ^ (s' + s₀ + C₁) * (B.co F a).1) τ := fun a => by
      rw [hP a τ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.mul_apply, Pi.pow_apply]; ring
    rw [Finset.sum_congr rfl fun a _ => hR a]
    calc _ = bd Φ τ ^ c * bd Φ τ ^ (s' + s₀ + C₁) * (B.h.1 τ * (f'.1 τ * ((m : ℂ) * f τ))) := by ring
      _ = _ := by
        rw [hsum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by simp only [Pi.mul_apply, Pi.pow_apply]; ring
end MumfordTateTateForms.LU
