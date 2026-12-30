import Gln.ArtinConjecture.GaloisFields.RigidGeometry.PolydiscRing.StructureMap
set_option autoImplicit false
noncomputable section
open LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing MvPowerSeries

namespace ArtinGaloisProofs.PointPowerSeriesRing
variable {p : ℕ} [Fact p.Prime] {E : Cf p} {d : ℕ}

theorem norm_p_pos : 0 < ‖(p : Ql p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem p_C_inv : (p : MvPowerSeries (Fin d) E) * C ((p : E)⁻¹) = 1 := by
  rw [← map_natCast (C (σ := Fin d) (R := E)) p, ← map_mul, mul_inv_cancel₀ (p_ne E), map_one]

theorem small_of_max (fd : FiniteDimensional ℚ_[p] E) :
    ∃ N : ℕ, ∀ o : OE E, o ∈ maximalIdeal (OE E) ^ N → ‖(o : Ql p)‖ < ‖(p : Ql p)‖ := by
  obtain ⟨ϖ, h0, h1, h2⟩ := unif (E := E) fd
  have hm : maximalIdeal (OE E) = Ideal.span {ϖ} := le_antisymm
    (fun o ho => Ideal.mem_span_singleton.2 (h2 o (mem_lam.1 ho)))
    ((Ideal.span_singleton_le_iff_mem _).2 (mem_lam.2 h1))
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_p_pos (p := p)) h1
  refine ⟨N, fun o ho => ?_⟩
  rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ho
  have := norm_of_dvd ho
  rw [Subring.coe_pow, norm_pow] at this
  exact this.trans_lt hN

theorem max_pow_map {A B : CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[OE E] B.R) (k : ℕ) {a : A.R}
    (ha : a ∈ maximalIdeal A.R ^ k) : f a ∈ maximalIdeal B.R ^ k := by
  have h1 : (maximalIdeal A.R).map f ≤ maximalIdeal B.R :=
    Ideal.map_le_iff_le_comap.2 fun r hr => map_max f hr
  have h2 := Ideal.mem_map_of_mem f ha
  rw [Ideal.map_pow] at h2
  exact Ideal.pow_right_mono h1 k h2

set_option maxHeartbeats 400000 in
theorem nil_ex (fd : FiniteDimensional ℚ_[p] E) {t : ℕ} (ht : 1 ≤ t) {A₀ A : CompleteNoetherianLocalAlgebra E}
    {ι₀ : A₀.R →+* MvPowerSeries (Fin d) E} {ι : A.R →+* MvPowerSeries (Fin d) E}
    (h₀ : ArtinGalois.DeformationLinkStatements.IsPt E d 0 A₀ ι₀) (h : ArtinGalois.DeformationLinkStatements.IsPt E d t A ι) (j : A₀.R →ₐ[OE E] A.R)
    (hj : ∀ a, ι (j a) = ι₀ a) :
    ∃ k, (maximalIdeal A₀.R ^ k).map j ≤ Ideal.span {(p : A.R)} := by
  obtain ⟨f, -, hf, -⟩ := iso_of_pt h₀ (ArtinGaloisProofs.PointPowerSeriesRing.isPt_zero E fd (d := d))
  obtain ⟨N₁, hN₁⟩ := small_of_max fd
  obtain ⟨N, hN⟩ : ∃ N, N = N₁ + d * t + 1 := ⟨_, rfl⟩
  refine ⟨N + N, Ideal.map_le_iff_le_comap.2 fun a ha => Ideal.mem_comap.2 ?_⟩
  have hfa : (f a : MvPowerSeries (Fin d) (OE E)) ∈ maximalIdeal (MvPowerSeries (Fin d) (OE E)) ^ (N + N) :=
    max_pow_map f _ ha
  have hco : ∀ b : Fin d →₀ ℕ, coeff b (ι₀ a) = toE E (coeff b (f a : MvPowerSeries (Fin d) (OE E))) :=
    fun b => by rw [← hf a]; erw [coeff_map]
  have hrange : ι₀ a * C ((p : E)⁻¹) ∈ ι.range := by
    refine (h.rng _).2 fun b => ?_
    rw [coeff_mul_C, hco]
    have e1 : (((toE E (coeff b (f a : MvPowerSeries (Fin d) (OE E))) * (p : E)⁻¹ : E)) : Ql p) =
        ((coeff b (f a : MvPowerSeries (Fin d) (OE E)) : OE E) : Ql p) * (p : Ql p)⁻¹ := by push_cast; rfl
    rw [e1, norm_mul, norm_inv]
    rcases Nat.eq_zero_or_pos (∑ i, b i / t) with hK | hK
    · rw [hK, pow_zero, mul_one]
      have hlt : ∀ i, b i < t := fun i => by
        have := (Finset.sum_eq_zero_iff.1 hK) i (Finset.mem_univ _)
        rwa [Nat.div_eq_zero_iff, or_iff_right (by omega)] at this
      have hdeg : b.degree < N := by
        rw [Finsupp.degree_eq_sum]
        have : ∑ i, b i ≤ ∑ _i : Fin d, t := Finset.sum_le_sum fun i _ => (hlt i).le
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
        omega
      have hc := coeff_mem hfa hdeg
      have hn := hN₁ _ (Ideal.pow_le_pow_right (by omega) hc)
      rw [mul_inv_le_iff₀ norm_p_pos, one_mul]
      exact hn.le
    · obtain ⟨K, hK'⟩ : ∃ K, ∑ i, b i / t = K + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hK).symm⟩
      rw [hK', pow_succ, mul_assoc, ← mul_assoc _ (‖(p : Ql p)‖ ^ K), mul_comm _ (‖(p : Ql p)‖ ^ K),
        mul_assoc, inv_mul_cancel₀ norm_p_ne, mul_one]
      exact mul_le_one₀ (nle _) (pow_nonneg (norm_nonneg _) _)
        (pow_le_one₀ (norm_nonneg _) norm_l.le)
  obtain ⟨c, hc⟩ := hrange
  refine Ideal.mem_span_singleton'.2 ⟨c, h.inj ?_⟩
  rw [map_mul, hc, map_natCast, hj, mul_assoc, mul_comm (C _), p_C_inv, mul_one]

end ArtinGaloisProofs.PointPowerSeriesRing
