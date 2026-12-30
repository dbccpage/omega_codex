import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.RingOfIntegersStatement

namespace AbsoluteGrothendieck.GaussFields.H1

open WittVector Ideal

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] {p : ℕ} [Fact p.Prime]

theorem ultrametricClosedUnitBallSubring_mem {x : K} : x ∈ ultrametricClosedUnitBallSubring K ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem ultrametricClosedUnitBallSubring_norm_le (x : ultrametricClosedUnitBallSubring K) : ‖(x : K)‖ ≤ 1 := x.2

variable [Fact ¬IsUnit (p : ultrametricClosedUnitBallSubring K)] [IsAdicComplete (span {(p : ultrametricClosedUnitBallSubring K)}) (ultrametricClosedUnitBallSubring K)]

def af1_r (n : ℕ) (x : PreTilt (ultrametricClosedUnitBallSubring K) p) : ultrametricClosedUnitBallSubring K :=
  (((_root_.frobeniusEquiv (PreTilt (ultrametricClosedUnitBallSubring K) p) p).symm)^[n] x).untilt

theorem af1_r_pow (n : ℕ) (x : PreTilt (ultrametricClosedUnitBallSubring K) p) : af1_r n x ^ p ^ n = x.untilt :=
  PreTilt.untilt_iterate_frobeniusEquiv_symm_pow x n

theorem af1_r_mk (n : ℕ) (x : PreTilt (ultrametricClosedUnitBallSubring K) p) :
    Ideal.Quotient.mk _ (af1_r n x) = PreTilt.coeff n x := by
  rw [af1_r, PreTilt.mk_untilt_eq_coeff_zero, PreTilt.coeff_iterate_frobeniusEquiv_symm, zero_add]

theorem af1_r_succ_pow (n : ℕ) (x : PreTilt (ultrametricClosedUnitBallSubring K) p) : af1_r (n + 1) x ^ p = af1_r n x := by
  have := PreTilt.untilt_iterate_frobeniusEquiv_symm_pow
    (((_root_.frobeniusEquiv (PreTilt (ultrametricClosedUnitBallSubring K) p) p).symm)^[n] x) 1
  rw [pow_one, Function.iterate_one] at this
  rw [af1_r, af1_r, Function.iterate_succ_apply']
  exact this

theorem af1_r_mul (n : ℕ) (x y : PreTilt (ultrametricClosedUnitBallSubring K) p) : af1_r n (x * y) = af1_r n x * af1_r n y := by
  rw [af1_r, af1_r, af1_r, iterate_map_mul, map_mul]

theorem af1_untilt_eq_zero {x : PreTilt (ultrametricClosedUnitBallSubring K) p} (hx : x.untilt = 0) : x = 0 := by
  apply Perfection.ext
  intro n
  have h1 : af1_r n x ^ p ^ n = 0 := by rw [af1_r_pow, hx]
  have h2 : af1_r n x = 0 := pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h1
  have h3 := af1_r_mk n x
  rw [h2, map_zero] at h3
  exact h3.symm

theorem af1_untilt_ne_zero {x : PreTilt (ultrametricClosedUnitBallSubring K) p} (hx : x ≠ 0) : (x.untilt : K) ≠ 0 := by
  intro h
  exact hx (af1_untilt_eq_zero (Subtype.ext h))

theorem af1_dvd_of_norm_le {x y : PreTilt (ultrametricClosedUnitBallSubring K) p} (hy : y ≠ 0)
    (hxy : ‖(x.untilt : K)‖ ≤ ‖(y.untilt : K)‖) : ∃ z, x = y * z := by
  have hpn : ∀ n, p ^ n ≠ 0 := fun n => pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hry : ∀ n, (af1_r n y : K) ≠ 0 := by
    intro n h
    apply af1_untilt_ne_zero hy
    rw [← af1_r_pow n y, Subring.coe_pow, h, zero_pow (hpn n)]
  have hle : ∀ n, ‖(af1_r n x : K)‖ ≤ ‖(af1_r n y : K)‖ := by
    intro n
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (hpn n), ← norm_pow, ← norm_pow,
      ← Subring.coe_pow, ← Subring.coe_pow, af1_r_pow, af1_r_pow]
    exact hxy
  let q : ℕ → ultrametricClosedUnitBallSubring K := fun n => ⟨(af1_r n x : K) / (af1_r n y : K), by
    rw [ultrametricClosedUnitBallSubring_mem, norm_div]
    exact div_le_one_of_le₀ (hle n) (norm_nonneg _)⟩
  have hq : ∀ n, q (n + 1) ^ p = q n := by
    intro n
    apply Subtype.ext
    simp only [q, Subring.coe_pow, div_pow]
    rw [← Subring.coe_pow, ← Subring.coe_pow, af1_r_succ_pow, af1_r_succ_pow]
  let z : PreTilt (ultrametricClosedUnitBallSubring K) p :=
    (⟨fun n => Ideal.Quotient.mk _ (q n), fun n => by rw [← map_pow, hq]⟩ :
      Perfection (ModP (ultrametricClosedUnitBallSubring K) p) p)
  have hz : ∀ n, PreTilt.coeff n z = Ideal.Quotient.mk _ (q n) := fun n => rfl
  refine ⟨z, ?_⟩
  apply Perfection.ext
  intro n
  have : PreTilt.coeff n x = PreTilt.coeff n (y * z) := by
    rw [map_mul, hz, ← af1_r_mk, ← af1_r_mk, ← map_mul]
    congr 1
    apply Subtype.ext
    simp only [q, Subring.coe_mul]
    rw [mul_div_cancel₀ _ (hry n)]
  exact this

theorem af1_coeff_zero_iff (hp0 : (p : K) ≠ 0) (x : PreTilt (ultrametricClosedUnitBallSubring K) p) :
    PreTilt.coeff 0 x = 0 ↔ ‖(x.untilt : K)‖ ≤ ‖(p : K)‖ := by
  rw [← PreTilt.mk_untilt_eq_coeff_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, hc⟩
    rw [← hc, Subring.coe_mul, norm_mul]
    have : ((p : ultrametricClosedUnitBallSubring K) : K) = (p : K) := by simp
    rw [this]
    exact mul_le_of_le_one_left (norm_nonneg _) (ultrametricClosedUnitBallSubring_norm_le c)
  · intro h
    refine ⟨⟨(x.untilt : K) / p, ?_⟩, ?_⟩
    · rw [ultrametricClosedUnitBallSubring_mem, norm_div]
      exact div_le_one_of_le₀ h (norm_nonneg _)
    · apply Subtype.ext
      simp only [Subring.coe_mul, Subring.coe_natCast]
      field_simp

theorem af1_isDomain_tilt : IsDomain (PreTilt (ultrametricClosedUnitBallSubring K) p) := by
  have : Nontrivial (PreTilt (ultrametricClosedUnitBallSubring K) p) := ⟨⟨0, 1, fun h => by
    have := congrArg (PreTilt.coeff 0) h
    rw [map_zero, map_one] at this
    exact zero_ne_one this⟩⟩
  have : NoZeroDivisors (PreTilt (ultrametricClosedUnitBallSubring K) p) := ⟨fun {x y} h => by
    have h0 : (0 : PreTilt (ultrametricClosedUnitBallSubring K) p).untilt = 0 := Perfection.teichmuller_zero
    have h1 : x.untilt * y.untilt = 0 := by rw [← map_mul, h, h0]
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inl (af1_untilt_eq_zero h2)
    · exact Or.inr (af1_untilt_eq_zero h2)⟩
  exact NoZeroDivisors.to_isDomain _

end

end AbsoluteGrothendieck.GaussFields.H1
