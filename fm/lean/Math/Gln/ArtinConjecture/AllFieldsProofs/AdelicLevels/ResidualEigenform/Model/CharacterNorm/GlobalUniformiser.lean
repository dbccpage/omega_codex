import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Model.CharacterNorm.LocalNorm
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel.Cong
open NumberField IsDedekindDomain HeightOneSpectrum
open AdelicSymplecticBasics (Pl Fv)
open scoped Classical

variable {k : Type} [Field k] [NumberField k]

theorem exists_unif (S : Finset (Pl k)) (w : Pl k) (hw : w ∈ S) :
    ∃ y : 𝓞 k, y ∈ w.asIdeal ∧ y ∉ w.asIdeal ^ 2 ∧ ∀ u ∈ S, u ≠ w → y ∉ u.asIdeal := by
  obtain ⟨π, hπ, hπ2⟩ := SetLike.exists_of_lt (Ideal.pow_lt_self w.asIdeal w.ne_bot w.isPrime.ne_top 2 le_rfl)
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) (fun u : Pl k => u.asIdeal)
    (fun u => if u = w then 2 else 1) (fun u _ => Ideal.prime_of_isPrime u.ne_bot u.isPrime)
    (fun u _ v _ huv h => huv (HeightOneSpectrum.ext h)) (fun u => if u.1 = w then π else 1)
  have hw' := hy w hw
  simp only [if_true] at hw'
  have hyw2 : y - π ∈ w.asIdeal ^ 2 := hw'
  refine ⟨y, ?_, ?_, fun u hu huw => ?_⟩
  · have h1 : y - π ∈ w.asIdeal := Ideal.pow_le_self two_ne_zero hyw2
    simpa using w.asIdeal.add_mem h1 hπ
  · intro h
    exact hπ2 (by simpa using (w.asIdeal ^ 2).sub_mem h hyw2)
  · have hu' := hy u hu
    simp only [huw, if_false, pow_one] at hu'
    intro h
    have := u.asIdeal.sub_mem h hu'
    simp only [sub_sub_cancel] at this
    exact u.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)

theorem not_dvd_absNorm (p : ℕ) [hp : Fact p.Prime] {I : Ideal (𝓞 k)} (hI0 : I ≠ ⊥)
    (hI : I ⊔ Ideal.span {(p : 𝓞 k)} = ⊤) : ¬ p ∣ Ideal.absNorm I := by
  intro hdvd
  haveI := Ideal.finiteQuotientOfFreeOfNeBot I hI0
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hdvd
  obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card' p hdvd
  have hpa : (p : 𝓞 k ⧸ I) * a = 0 := by
    rw [← nsmul_eq_mul, ← ha, addOrderOf_nsmul_eq_zero]
  obtain ⟨i, hi, c, hc, e⟩ := Submodule.mem_sup.1 (hI ▸ Submodule.mem_top : (1 : 𝓞 k) ∈ I ⊔ Ideal.span {(p : 𝓞 k)})
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  have ha0 : a = 0 := by
    calc a = a * Ideal.Quotient.mk I 1 := by rw [map_one, mul_one]
      _ = a * (Ideal.Quotient.mk I i + Ideal.Quotient.mk I d * p) := by rw [← e, map_add, map_mul, map_natCast]
      _ = 0 := by rw [Ideal.Quotient.eq_zero_iff_mem.2 hi, zero_add, mul_comm (Ideal.Quotient.mk I d), ← mul_assoc,
                    mul_comm a, hpa, zero_mul]
  rw [ha0, addOrderOf_zero] at ha
  exact hp.out.one_lt.ne ha

theorem norm_unif (p : ℕ) [hp : Fact p.Prime] (w : Pl k) {y : 𝓞 k} (hy1 : y ∈ w.asIdeal) (hy2 : y ∉ w.asIdeal ^ 2)
    (hyo : ∀ u : Pl k, (p : 𝓞 k) ∈ u.asIdeal → u ≠ w → y ∉ u.asIdeal) (hw : Ideal.absNorm w.asIdeal = p ^ 2) :
    ‖algebraMap ℚ (AutomorphyLiftingStatement.Ql p) (Algebra.norm ℚ (y : k))‖ = ((p : ℝ) ^ 2)⁻¹ := by
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hy1)
  have hcop : I ⊔ Ideal.span {(p : 𝓞 k)} = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    have hpM : (p : 𝓞 k) ∈ M := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hM0 : M ≠ ⊥ := by
      intro h
      rw [h, Ideal.mem_bot] at hpM
      exact hp.out.ne_zero (by exact_mod_cast hpM)
    let u : Pl k := ⟨M, hM.isPrime, hM0⟩
    have hIM : I ≤ M := le_trans le_sup_left hle
    by_cases huw : u = w
    · apply hy2
      have : Ideal.span {y} ≤ w.asIdeal ^ 2 := by
        rw [hI, pow_two]
        have hIw : I ≤ w.asIdeal := by rw [← huw]; exact hIM
        exact Ideal.mul_mono_right hIw
      exact this (Ideal.mem_span_singleton_self y)
    · have hyI : y ∈ I := by
        have h0 : y ∈ Ideal.span {y} := Ideal.mem_span_singleton_self y
        rw [hI] at h0
        exact (Ideal.mul_le_right : w.asIdeal * I ≤ I) h0
      exact hyo u hpM huw (show y ∈ M from hIM hyI)
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hI
    exact hy2 (hI ▸ Ideal.zero_mem _)
  have hnd := not_dvd_absNorm p hI0 hcop
  have hN : (Algebra.norm ℤ y).natAbs = p ^ 2 * Ideal.absNorm I := by
    rw [← Ideal.absNorm_span_singleton, hI, map_mul, hw]
  set z := Algebra.norm ℤ y with hz
  have hq : algebraMap ℚ (AutomorphyLiftingStatement.Ql p) (Algebra.norm ℚ (y : k)) = algebraMap ℚ_[p] (AutomorphyLiftingStatement.Ql p) ((z : ℤ) : ℚ_[p]) := by
    rw [← Algebra.coe_norm_int, ← hz, map_intCast, map_intCast]
  rw [hq, PadicAlgCl.norm_extends]
  have hzn : ‖((z : ℤ) : ℚ_[p])‖ = ‖((z.natAbs : ℕ) : ℚ_[p])‖ := by
    rcases Int.natAbs_eq z with h | h
    · rw [h]; simp
    · rw [h]; simp
  rw [hzn, hN]
  push_cast
  rw [norm_mul, norm_pow, Padic.norm_p]
  have ha : ‖((Ideal.absNorm I : ℕ) : ℚ_[p])‖ = 1 := by
    have h1 : ‖((Ideal.absNorm I : ℤ) : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
    have h2 : ¬ ‖((Ideal.absNorm I : ℤ) : ℤ_[p])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]; exact_mod_cast hnd
    rw [PadicInt.norm_def] at h1 h2
    have : ‖((Ideal.absNorm I : ℤ) : ℚ_[p])‖ = 1 := le_antisymm (by simpa using h1) (not_lt.1 (by simpa using h2))
    simpa using this
  rw [ha, mul_one, inv_pow]

end ArtinAllFieldsProofs.ResidualEigenfunction.IntegralHighestWeightModel.Cong
