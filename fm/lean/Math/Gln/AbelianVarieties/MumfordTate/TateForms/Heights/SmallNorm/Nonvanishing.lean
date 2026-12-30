import Mathlib
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallNorm.BasisElements

open MvPolynomial

namespace MumfordTateTateForms.LU

variable {R : Type*} [CommRing R] {δ : ℕ} {B : Type*} [Fintype B] [DecidableEq B]

theorem monomial_term_eq_aeval_mul_monomialBasisElement (ω : Module.Basis B ℤ R) (c : ℤ) (i : ℕ) (l : Fin δ) (b : B) :
    c • (X false ^ i * X true ^ (l : ℕ) * C (ω b) : MvPolynomial Bool R) =
      Polynomial.aeval (X false : MvPolynomial Bool R) (Polynomial.C c * Polynomial.X ^ i) * MonomialBasisElement ω (l, b) := by
  simp only [MonomialBasisElement]
  rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, zsmul_eq_mul, eq_intCast]
  ring

theorem aeval_det_mem_span_pair (hδ : 0 < δ) (ω : Module.Basis B ℤ R) (f g0 : MvPolynomial Bool R)
    (G : Matrix (Fin δ × B) (Fin δ × B) (Polynomial ℤ))
    (hG : ∀ v, g0 * MonomialBasisElement ω v - ∑ w, Polynomial.aeval (X false : MvPolynomial Bool R) (G v w) * MonomialBasisElement ω w ∈ Ideal.span {f}) :
    Polynomial.aeval (X false : MvPolynomial Bool R) G.det ∈ Ideal.span {g0, f} := by
  have hI : Ideal.span {f} ≤ Ideal.span {g0, f} := Ideal.span_mono (by simp)
  obtain ⟨π, hπ⟩ : ∃ π : MvPolynomial Bool R →+* (MvPolynomial Bool R ⧸ Ideal.span {g0, f}),
      π = Ideal.Quotient.mk (Ideal.span {g0, f}) := ⟨_, rfl⟩
  have hπ0 : ∀ x, π x = 0 ↔ x ∈ Ideal.span {g0, f} := fun x => by
    rw [hπ]; exact Ideal.Quotient.eq_zero_iff_mem
  have hg0q : π g0 = 0 := (hπ0 _).mpr (Ideal.subset_span (by simp))
  have hrow : ∀ v, ∑ w, π (Polynomial.aeval (X false : MvPolynomial Bool R) (G v w)) * π (MonomialBasisElement ω w) = 0 := by
    intro v
    have h1 := (hπ0 _).mpr (hI (hG v))
    rw [map_sub, map_mul, hg0q, zero_mul, zero_sub, neg_eq_zero, map_sum] at h1
    simpa only [map_mul] using h1
  let ψ : Polynomial ℤ →+* (MvPolynomial Bool R ⧸ Ideal.span {g0, f}) :=
    π.comp (Polynomial.aeval (X false : MvPolynomial Bool R)).toRingHom
  let E : Fin δ × B → (MvPolynomial Bool R ⧸ Ideal.span {g0, f}) := fun w => π (MonomialBasisElement ω w)
  have hME : Matrix.mulVec (ψ.mapMatrix G) E = 0 := by
    funext v
    simpa [Matrix.mulVec, dotProduct, ψ, E] using hrow v
  have hdet : (ψ.mapMatrix G).det • E = 0 := by
    have h1 : Matrix.mulVec ((ψ.mapMatrix G).adjugate * ψ.mapMatrix G) E = 0 := by
      rw [← Matrix.mulVec_mulVec, hME, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    exact h1
  have hcol : ∀ w, π (Polynomial.aeval (X false : MvPolynomial Bool R) G.det) * E w = 0 := by
    intro w
    have h1 := congrFun hdet w
    rw [← RingHom.map_det] at h1
    simpa [ψ] using h1
  have h1 : (1 : R) = ∑ b, ((ω.repr 1 b : ℤ) : R) * ω b := by
    simpa only [zsmul_eq_mul] using (ω.sum_repr 1).symm
  rw [← hπ0]
  have hC1 : π (Polynomial.aeval (X false : MvPolynomial Bool R) G.det) = π (Polynomial.aeval (X false : MvPolynomial Bool R) G.det) * π (C 1) := by
    rw [map_one, map_one, mul_one]
  rw [hC1, h1, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  have hw := hcol ((⟨0, hδ⟩ : Fin δ), b)
  simp only [E, MonomialBasisElement, Fin.val_mk, pow_zero, one_mul] at hw
  rw [map_mul, map_mul, mul_left_comm, hw, mul_zero]

theorem dvd_mul_basisCombination_of_vecMul_eq_zero (ω : Module.Basis B ℤ R) (f g0 : MvPolynomial Bool R)
    (G : Matrix (Fin δ × B) (Fin δ × B) (Polynomial ℤ))
    (hG : ∀ v, g0 * MonomialBasisElement ω v - ∑ w, Polynomial.aeval (X false : MvPolynomial Bool R) (G v w) * MonomialBasisElement ω w ∈ Ideal.span {f})
    (z : Fin δ × B → Polynomial ℤ) (hz : Matrix.vecMul z G = 0) :
    f ∣ g0 * ∑ v, Polynomial.aeval (X false : MvPolynomial Bool R) (z v) * MonomialBasisElement ω v := by
  obtain ⟨π1, hπ1⟩ : ∃ π1 : MvPolynomial Bool R →+* (MvPolynomial Bool R ⧸ Ideal.span {f}),
      π1 = Ideal.Quotient.mk (Ideal.span {f}) := ⟨_, rfl⟩
  have hπ10 : ∀ x, π1 x = 0 ↔ x ∈ Ideal.span {f} := fun x => by
    rw [hπ1]; exact Ideal.Quotient.eq_zero_iff_mem
  have hGq : ∀ v, π1 g0 * π1 (MonomialBasisElement ω v) = ∑ w, π1 (Polynomial.aeval (X false : MvPolynomial Bool R) (G v w)) * π1 (MonomialBasisElement ω w) := by
    intro v
    have h1 := (hπ10 _).mpr (hG v)
    rw [map_sub, sub_eq_zero, map_mul, map_sum] at h1
    simpa only [map_mul] using h1
  have hzq : ∀ w, ∑ v, π1 (Polynomial.aeval (X false : MvPolynomial Bool R) (z v)) * π1 (Polynomial.aeval (X false : MvPolynomial Bool R) (G v w)) = 0 := by
    intro w
    have h1 := congrArg (fun p => π1 (Polynomial.aeval (X false : MvPolynomial Bool R) p)) (congrFun hz w)
    simpa [Matrix.vecMul, dotProduct, map_sum, map_mul] using h1
  have hsq : π1 (g0 * ∑ v, Polynomial.aeval (X false : MvPolynomial Bool R) (z v) * MonomialBasisElement ω v) = 0 := by
    rw [map_mul, map_sum, Finset.mul_sum]
    calc ∑ v, π1 g0 * π1 (Polynomial.aeval (X false : MvPolynomial Bool R) (z v) * MonomialBasisElement ω v)
        = ∑ v, ∑ w, π1 (Polynomial.aeval (X false : MvPolynomial Bool R) (z v)) * π1 (Polynomial.aeval (X false : MvPolynomial Bool R) (G v w)) * π1 (MonomialBasisElement ω w) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [map_mul, mul_left_comm, hGq, Finset.mul_sum]
          exact Finset.sum_congr rfl fun w _ => by ring
      _ = ∑ w, (∑ v, π1 (Polynomial.aeval (X false : MvPolynomial Bool R) (z v)) * π1 (Polynomial.aeval (X false : MvPolynomial Bool R) (G v w))) * π1 (MonomialBasisElement ω w) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w _ => by rw [Finset.sum_mul]
      _ = 0 := Finset.sum_eq_zero fun w _ => by rw [hzq, zero_mul]
  exact Ideal.mem_span_singleton.mp ((hπ10 _).mp hsq)

theorem monomialBasisCoordinate_zero (ω : Module.Basis B ℤ R) (k l : ℕ) (b : B) :
    MonomialBasisCoordinate ω k l b (0 : MvPolynomial Bool R) = 0 := by
  simp [MonomialBasisCoordinate]

theorem sum_aeval_C_mul_X_pow_mul_element_ne_zero {n : ℕ} (ω : Module.Basis B ℤ R) (c : (Fin n × Fin δ) × B → ℤ) (hc : c ≠ 0) :
    (∑ z : (Fin n × Fin δ) × B, Polynomial.aeval (X false : MvPolynomial Bool R) (Polynomial.C (c z) * Polynomial.X ^ (z.1.1 : ℕ)) *
      MonomialBasisElement ω (z.1.2, z.2)) ≠ 0 := by
  obtain ⟨z0, hz0'⟩ := Function.ne_iff.mp hc
  intro h
  have hL := monomialBasisCoordinate_sum_aeval_mul_element ω (z0.1.1 : ℕ) z0.1.2 z0.2
    (fun z : (Fin n × Fin δ) × B => Polynomial.C (c z) * Polynomial.X ^ (z.1.1 : ℕ))
    (fun z => (z.1.2, z.2))
  beta_reduce at hL
  rw [h, monomialBasisCoordinate_zero] at hL
  have hsum : (∑ z : (Fin n × Fin δ) × B, if (z.1.2, z.2) = (z0.1.2, z0.2) then
      (Polynomial.C (c z) * Polynomial.X ^ (z.1.1 : ℕ)).coeff (z0.1.1 : ℕ) else 0) = c z0 := by
    rw [Finset.sum_eq_single z0]
    · rw [if_pos rfl, Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    · intro z _ hz
      rw [Polynomial.coeff_C_mul_X_pow]
      by_cases h1 : (z.1.2, z.2) = (z0.1.2, z0.2)
      · by_cases h2 : (z0.1.1 : ℕ) = z.1.1
        · exact absurd (Prod.ext (Prod.ext (Fin.ext h2.symm) (Prod.ext_iff.mp h1).1)
            (Prod.ext_iff.mp h1).2) hz
        · rw [if_pos h1, if_neg h2]
      · rw [if_neg h1]
    · intro h; exact absurd (Finset.mem_univ z0) h
  exact hz0' (by rw [Pi.zero_apply, ← hsum, ← hL])

theorem basisCombination_ne_zero_of_ne_zero (ω : Module.Basis B ℤ R) (z : Fin δ × B → Polynomial ℤ) (hz0 : z ≠ 0) :
    (∑ v, Polynomial.aeval (X false : MvPolynomial Bool R) (z v) * MonomialBasisElement ω v) ≠ 0 := by
  obtain ⟨v0, hv0⟩ := Function.ne_iff.mp hz0
  obtain ⟨k0, hk0⟩ : ∃ k, (z v0).coeff k ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hv0 (Polynomial.ext fun k => by rw [hcon k, Pi.zero_apply, Polynomial.coeff_zero])
  intro h
  have hL := monomialBasisCoordinate_sum_aeval_mul_element ω k0 v0.1 v0.2 z (fun v => v)
  beta_reduce at hL
  rw [h, monomialBasisCoordinate_zero, Finset.sum_ite_eq'] at hL
  simp only [Finset.mem_univ, ↓reduceIte, Prod.mk.eta] at hL
  exact hk0 hL.symm

end MumfordTateTateForms.LU
