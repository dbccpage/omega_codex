import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.RootOfUnityNorms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.Period

namespace AbsoluteGrothendieck.GaussFields.H1

open WittVector Ideal

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {p : ℕ} [hp : Fact p.Prime]
variable [Fact ¬IsUnit (p : ultrametricClosedUnitBallSubring K)] [IsAdicComplete (span {(p : ultrametricClosedUnitBallSubring K)}) (ultrametricClosedUnitBallSubring K)]

theorem af1_omega_coeff_zero (ε : PreTilt (ultrametricClosedUnitBallSubring K) p) :
    (af1_omega p ε).coeff 0 = ∑ i ∈ Finset.range p, tiltPthRoot p ε ^ i := by
  rw [af1_omega, ← constantCoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, constantCoeff_apply, teichmuller_coeff_zero]

theorem af1_t_eq (ε : PreTilt (ultrametricClosedUnitBallSubring K) p) :
    teichmuller p ε - 1 = af1_omega p ε * (teichmuller p (tiltPthRoot p ε) - 1) := by
  have hpow : teichmuller p (tiltPthRoot p ε) ^ p = teichmuller p ε := by
    rw [← map_pow]
    congr 1
    have := (_root_.frobeniusEquiv (PreTilt (ultrametricClosedUnitBallSubring K) p) p).apply_symm_apply ε
    rwa [_root_.frobeniusEquiv_apply, frobenius_def] at this
  rw [af1_omega, geom_sum_mul, hpow]

theorem ultrametricClosedUnitBallSubring_noPTorsion (hp0 : (p : K) ≠ 0) : af1_NoPTorsion (ultrametricClosedUnitBallSubring K) p := by
  intro r hr
  apply Subtype.ext
  have := congrArg Subtype.val hr
  simp only [Subring.coe_mul, Subring.coe_natCast, Subring.coe_zero] at this
  exact (mul_eq_zero.mp this).resolve_left hp0

theorem af1_omega_facts (hp0 : 0 < ‖(p : K)‖) (hp1 : ‖(p : K)‖ < 1)
    (ε : PreTilt (ultrametricClosedUnitBallSubring K) p) (hε : ε.untilt = 1) (hε1 : (tiltPthRoot p ε).untilt ≠ 1) :
    (tiltPthRoot p ε).untilt - 1 ∈ nonZeroDivisors (ultrametricClosedUnitBallSubring K) ∧
      (af1_omega p ε).coeff 0 ∈ nonZeroDivisors (PreTilt (ultrametricClosedUnitBallSubring K) p) ∧
      (∀ x : PreTilt (ultrametricClosedUnitBallSubring K) p, PreTilt.coeff 0 x = 0 → ∃ y, x = (af1_omega p ε).coeff 0 * y) ∧
      af1_IsKerGen (ultrametricClosedUnitBallSubring K) p (af1_omega p ε) ∧
      RingHom.ker (fontaineTheta (ultrametricClosedUnitBallSubring K) p) = span {af1_omega p ε} ∧
      teichmuller p ε - 1 = af1_omega p ε * (teichmuller p (tiltPthRoot p ε) - 1) := by
  have hpp := hp.out
  have hpK : (p : K) ≠ 0 := norm_pos_iff.mp hp0
  have : IsDomain (PreTilt (ultrametricClosedUnitBallSubring K) p) := af1_isDomain_tilt
  set ε₁ := tiltPthRoot p ε with hε₁
  have hr1 : af1_r 1 ε = ε₁.untilt := rfl
  have hz1 : ((ε₁.untilt : ultrametricClosedUnitBallSubring K) : K) ^ p = 1 := by
    have := af1_r_pow 1 ε
    rw [hr1, pow_one, hε] at this
    rw [← Subring.coe_pow, this, Subring.coe_one]
  have huntiltNeOne : ((ε₁.untilt : ultrametricClosedUnitBallSubring K) : K) ≠ 1 := by
    intro h; apply hε1; apply Subtype.ext; rw [h, Subring.coe_one]
  have hprim : IsPrimitiveRoot ((ε₁.untilt : ultrametricClosedUnitBallSubring K) : K) p :=
    isPrimitiveRoot_of_mem_nthRootsFinset hpp
      ((Polynomial.mem_nthRootsFinset hpp.pos 1).mpr hz1) huntiltNeOne
  set ζ₂ : K := (af1_r 1 ε₁ : K) with hζ₂
  have hz2 : ζ₂ ^ p = (ε₁.untilt : K) := by
    have := af1_r_pow 1 ε₁
    rw [pow_one] at this
    rw [hζ₂, ← Subring.coe_pow, this]
  have hN2 := norm_root_primitiveRoot_sub_one_pow hprim hz2 hp0 hp1
  have hN1 := norm_primitiveRoot_sub_one_pow_pred hprim
  set a1 := ‖(ε₁.untilt : K) - 1‖ with ha1
  set a2 := ‖ζ₂ - 1‖ with ha2
  have ha1pos : 0 < a1 := norm_pos_iff.mpr (sub_ne_zero.mpr huntiltNeOne)
  have ha2pos : 0 < a2 := by
    rcases (norm_nonneg (ζ₂ - 1)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : a2 = 0 := by rw [ha2]; exact h.symm
      rw [h0, zero_pow hpp.ne_zero] at hN2
      linarith
  set s : K := ∑ i ∈ Finset.range p, ζ₂ ^ i with hs
  have hsmul : s * (ζ₂ - 1) = (ε₁.untilt : K) - 1 := by rw [hs, geom_sum_mul, hz2]
  have hsnorm : ‖s‖ * a2 = a1 := by rw [ha1, ← hsmul, norm_mul]
  have hsp : ‖s‖ ^ p = ‖(p : K)‖ := by
    rw [← hN1]
    have h1 : ‖s‖ = a2 ^ (p - 1) := by
      have : a1 = a2 ^ (p - 1) * a2 := by rw [← pow_succ, Nat.sub_add_cancel hpp.one_le]; exact hN2.symm
      rw [this] at hsnorm
      exact mul_right_cancel₀ ha2pos.ne' hsnorm
    rw [h1, ← hN2, ← pow_mul, ← pow_mul, mul_comm]
  have hspos : 0 < ‖s‖ := by
    rcases (norm_nonneg s).lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h, zero_pow hpp.ne_zero] at hsp; linarith
  have hslt1 : ‖s‖ < 1 := by
    by_contra hc
    have : 1 ≤ ‖s‖ ^ p := one_le_pow₀ (not_lt.mp hc)
    linarith
  have hsgt : ‖(p : K)‖ < ‖s‖ := by
    rw [← hsp]; exact pow_lt_self_of_lt_one₀ hspos hslt1 hpp.one_lt
  set ω₀ := (af1_omega p ε).coeff 0 with hω₀
  have hω₀e : ω₀ = ∑ i ∈ Finset.range p, ε₁ ^ i := af1_omega_coeff_zero ε
  have hmk : Ideal.Quotient.mk (span {(p : ultrametricClosedUnitBallSubring K)}) (af1_r 1 ω₀) =
      Ideal.Quotient.mk _ (∑ i ∈ Finset.range p, af1_r 1 ε₁ ^ i) := by
    rw [af1_r_mk, hω₀e, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, map_pow, af1_r_mk]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hmk
  obtain ⟨c, hc⟩ := hmk
  have hr1eq : (af1_r 1 ω₀ : K) = s + (c : K) * p := by
    have := congrArg Subtype.val hc
    push_cast at this
    rw [hs, hζ₂]
    linear_combination -this
  have hcp : ‖(c : K) * p‖ < ‖s‖ := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (ultrametricClosedUnitBallSubring_norm_le c)) hsgt
  have hr1norm : ‖(af1_r 1 ω₀ : K)‖ = ‖s‖ := by
    rw [hr1eq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hcp),
      max_eq_left hcp.le]
  have hω₀norm : ‖(ω₀.untilt : K)‖ = ‖(p : K)‖ := by
    rw [← af1_r_pow 1 ω₀, pow_one, Subring.coe_pow, norm_pow, hr1norm, hsp]
  have hω₀ne : ω₀ ≠ 0 := by
    intro h
    have h0 : (0 : PreTilt (ultrametricClosedUnitBallSubring K) p).untilt = 0 := Perfection.teichmuller_zero
    rw [h, h0, Subring.coe_zero, norm_zero] at hω₀norm
    linarith
  have hgen : ∀ x : PreTilt (ultrametricClosedUnitBallSubring K) p, PreTilt.coeff 0 x = 0 → ∃ y, x = ω₀ * y := by
    intro x hx
    rw [af1_coeff_zero_iff hpK] at hx
    exact af1_dvd_of_norm_le hω₀ne (hx.trans hω₀norm.ge)
  have hζnzd : ε₁.untilt - 1 ∈ nonZeroDivisors (ultrametricClosedUnitBallSubring K) := by
    apply mem_nonZeroDivisors_of_ne_zero
    intro h
    apply huntiltNeOne
    have := congrArg Subtype.val h
    push_cast at this
    exact sub_eq_zero.mp this
  have ht := af1_t_eq (K := K) (p := p) ε
  have hθt : fontaineTheta (ultrametricClosedUnitBallSubring K) p (teichmuller p ε - 1) = 0 := by
    rw [map_sub, fontaineTheta_teichmuller, hε, map_one, sub_self]
  have hθω : fontaineTheta (ultrametricClosedUnitBallSubring K) p (af1_omega p ε) = 0 := by
    have h1 : fontaineTheta (ultrametricClosedUnitBallSubring K) p (teichmuller p ε₁ - 1) *
        fontaineTheta (ultrametricClosedUnitBallSubring K) p (af1_omega p ε) = 0 := by
      rw [← map_mul, mul_comm, ← ht, hθt]
    rw [map_sub, fontaineTheta_teichmuller, map_one] at h1
    exact (mem_nonZeroDivisors_iff.mp hζnzd).1 _ h1
  have hkg : af1_IsKerGen (ultrametricClosedUnitBallSubring K) p (af1_omega p ε) := ⟨hθω, hgen⟩
  exact ⟨hζnzd, mem_nonZeroDivisors_of_ne_zero hω₀ne, hgen, hkg,
    af1_KerTheta_thm (ultrametricClosedUnitBallSubring K) p _ (ultrametricClosedUnitBallSubring_noPTorsion hpK) hkg, ht⟩

end

end AbsoluteGrothendieck.GaussFields.H1
