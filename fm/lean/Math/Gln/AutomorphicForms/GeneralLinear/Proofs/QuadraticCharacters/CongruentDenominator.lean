import Gln.AutomorphicForms.GeneralLinear.Proofs.QuadraticCharacters.AbsoluteValueCongruence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DirichletNormCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Rq

variable {k : Type} [Field k] [NumberField k]

def den (ξ : k) : Ideal (𝓞 k) where
  carrier := {y | ∃ z : 𝓞 k, algebraMap (𝓞 k) k z = algebraMap (𝓞 k) k y * ξ}
  add_mem' := by
    rintro a b ⟨z, hz⟩ ⟨z', hz'⟩
    exact ⟨z + z', by rw [map_add, map_add, hz, hz']; ring⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c a ⟨z, hz⟩
    exact ⟨c * z, by rw [smul_eq_mul, map_mul, map_mul, hz]; ring⟩

theorem den_not_le (ξ : k) (v : Pl k) (h : v.valuation k ξ ≤ 1) : ¬ den ξ ≤ v.asIdeal := by
  intro hle
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 k) ξ
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbk : (algebraMap (𝓞 k) k b) ≠ 0 := by simpa using hb0
  have hvb : v.valuation k (algebraMap (𝓞 k) k b) ≠ 0 := (Valuation.ne_zero_iff _).mpr hbk
  rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr hvb), HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap] at h
  set n := (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {b} : Ideal (𝓞 k))).factors with hn
  have hvn : v.intValuation b = WithZero.exp (-(n : ℤ)) := v.intValuation_if_neg hb0
  have ha : a ∈ v.asIdeal ^ n := (v.intValuation_le_pow_iff_mem a n).mp (hvn ▸ h)
  have hbn : b ∈ v.asIdeal ^ n := (v.intValuation_le_pow_iff_mem b n).mp hvn.le
  have hbn1 : b ∉ v.asIdeal ^ (n + 1) := by
    intro hh
    have := (v.intValuation_le_pow_iff_mem b (n + 1)).mpr hh
    rw [hvn, WithZero.exp_le_exp] at this
    push_cast at this; omega
  obtain ⟨C, hC⟩ : v.asIdeal ^ n ∣ Ideal.span {b} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hbn)
  have hCP : ¬ C ≤ v.asIdeal := by
    intro hh
    apply hbn1
    have : Ideal.span {b} ≤ v.asIdeal ^ (n + 1) := by
      rw [hC, pow_succ]; exact Ideal.mul_mono_right hh
    exact this (Ideal.mem_span_singleton_self b)
  obtain ⟨c, hcC, hcP⟩ := SetLike.not_le_iff_exists.mp hCP
  apply hcP
  apply hle
  have : a * c ∈ Ideal.span {b} := by rw [hC]; exact Ideal.mul_mem_mul ha hcC
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp this
  refine ⟨z, ?_⟩
  have hz' : algebraMap (𝓞 k) k z * algebraMap (𝓞 k) k b = algebraMap (𝓞 k) k a * algebraMap (𝓞 k) k c := by
    rw [← map_mul, ← map_mul, hz]
  field_simp
  rw [hz']; ring

theorem exists_den (m : ℕ) (ξ : k) (h : ∀ v : Pl k, (m : 𝓞 k) ∈ v.asIdeal → v.valuation k ξ ≤ 1) :
    ∃ x y w : 𝓞 k, algebraMap (𝓞 k) k x = algebraMap (𝓞 k) k y * ξ ∧ y = 1 + m * w := by
  have htop : den ξ ⊔ Ideal.span {(m : 𝓞 k)} = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    have hd : den ξ ≤ P := le_sup_left.trans hle
    have hm : (m : 𝓞 k) ∈ P := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hP0 : P ≠ ⊥ := by
      rintro rfl
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 k) ξ
      have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
      have hbk : (algebraMap (𝓞 k) k b) ≠ 0 := by simpa using hb0
      exact hb0 ((Ideal.mem_bot).mp (hd ⟨a, by field_simp⟩))
    exact den_not_le ξ ⟨P, hP.isPrime, hP0⟩ (h ⟨P, hP.isPrime, hP0⟩ hm) hd
  obtain ⟨y, ⟨x, hx⟩, z, hz, hyz⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp htop)
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hz
  exact ⟨x, y, -w, hx, by rw [← hyz, ← hw]; ring⟩

end GeneralLinearForms.Proofs₂.DirichletNormCharacter
