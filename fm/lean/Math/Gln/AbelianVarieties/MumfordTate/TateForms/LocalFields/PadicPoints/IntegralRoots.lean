import Mathlib

noncomputable section
namespace MumfordTateTateForms.LU

theorem norm_root_le_one_of_monic₃ {p : ℕ} [Fact p.Prime] (P : Polynomial ℂ_[p]) (hP : P.Monic) (hc : ∀ i, ‖P.coeff i‖ ≤ 1)
    {x : ℂ_[p]} (hx : P.eval x = 0) : ‖x‖ ≤ 1 := by
  by_contra hlt
  push_neg at hlt
  set d := P.natDegree with hdd
  have hs : ‖∑ i ∈ Finset.range d, P.coeff i * x ^ i‖ ≤ ‖x‖ ^ (d - 1) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [norm_mul, norm_pow]
    calc ‖P.coeff i‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ i := by gcongr; exact hc i
      _ ≤ ‖x‖ ^ (d - 1) := by
          rw [one_mul]; exact pow_le_pow_right₀ hlt.le (by have := Finset.mem_range.1 hi; omega)
  have he : P.eval x = x ^ d + ∑ i ∈ Finset.range d, P.coeff i * x ^ i := by
    conv_lhs => rw [hP.as_sum]
    simp [Polynomial.eval_finset_sum, hdd]
  have hd : d ≠ 0 := by
    intro h0
    have h1 := he
    rw [hx, h0] at h1
    simp at h1
  have hlt2 : ‖∑ i ∈ Finset.range d, P.coeff i * x ^ i‖ < ‖x ^ d‖ := by
    rw [norm_pow]; exact hs.trans_lt (pow_lt_pow_right₀ hlt (by omega))
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt2.ne'
  rw [← he, hx, norm_zero, max_eq_left hlt2.le, norm_pow] at this
  exact absurd this.symm (pow_pos (by linarith) d).ne'

theorem exists_ringHom_lift_of_isIntegral {A B F : Type} [CommRing A] [CommRing B] [Field F] [IsAlgClosed F] (l : A →+* B) (χ : A →+* F)
    (hk : ∀ x, l x = 0 → χ x = 0) (hi : l.IsIntegral) : ∃ ψ : B →+* F, ∀ x, ψ (l x) = χ x := by
  letI := l.toAlgebra
  haveI : Algebra.IsIntegral A B := ⟨hi⟩
  let P := RingHom.ker χ
  haveI : P.IsPrime := RingHom.ker_isPrime χ
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal B) (fun x hx => by
    have hx' : algebraMap A B x ∈ (⊥ : Ideal B) := hx
    exact RingHom.mem_ker.2 (hk x ((Submodule.mem_bot _).1 hx')))
  haveI := hQ
  haveI : Q.LiesOver P := ⟨hQP.symm⟩
  letI : Algebra (A ⧸ P) F := χ.kerLift.toAlgebra
  haveI : FaithfulSMul (A ⧸ P) F := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective χ)
  haveI : Module.IsTorsionFree (A ⧸ P) (B ⧸ Q) := FaithfulSMul.to_isTorsionFree (A ⧸ P) (B ⧸ Q)
  haveI : Module.IsTorsionFree (A ⧸ P) F := FaithfulSMul.to_isTorsionFree (A ⧸ P) F
  haveI : Algebra.IsAlgebraic (A ⧸ P) (B ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let L : (B ⧸ Q) →ₐ[A ⧸ P] F := IsAlgClosed.lift
  refine ⟨L.toRingHom.comp (Ideal.Quotient.mk Q), fun x => ?_⟩
  show L (algebraMap (A ⧸ P) (B ⧸ Q) (Ideal.Quotient.mk P x)) = χ x
  rw [L.commutes]
  exact RingHom.kerLift_mk χ x

theorem norm_eval_le_one_of_coeff_le_one₂ {p : ℕ} [Fact p.Prime] (P : Polynomial ℂ_[p]) (hc : ∀ i, ‖P.coeff i‖ ≤ 1) {x : ℂ_[p]}
    (hx : ‖x‖ ≤ 1) : ‖P.eval x‖ ≤ 1 := by
  rw [Polynomial.eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_one₀ (hc j) (by positivity) (pow_le_one₀ (norm_nonneg _) hx)

theorem isIntegralElem_of_le_range {A B : Type} [CommRing A] [CommRing B] (l : A →+* B) (R : Subring B) (hR : R ≤ l.range)
    {x : B} (Q : Polynomial R) (hm : Q.Monic) (hQ : Q.eval₂ R.subtype x = 0) : l.IsIntegralElem x := by
  have hl : Q.map R.subtype ∈ Polynomial.lifts l := (Polynomial.lifts_iff_coeff_lifts _).2 fun j => by
    rw [Polynomial.coeff_map]; exact RingHom.mem_range.1 (hR (Q.coeff j).2)
  obtain ⟨Q', hQ'1, -, hQ'm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (hm.map _)
  exact ⟨Q', hQ'm, by rw [← Polynomial.eval_map, hQ'1, Polynomial.eval_map]; exact hQ⟩

end MumfordTateTateForms.LU
