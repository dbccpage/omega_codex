import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.IdeleClassCharacters
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.TowerIntegers

open NumberField IsDedekindDomain

namespace GeneralLinearForms.Proofs₂.UnitRootOfUnityCongruence
open GeneralLinearForms.SatakeSystemBackground RamanujanSelberg

section
variable {K : Type} [Field K] [NumberField K]

theorem natCast_not_unit (n : ℕ) (hn : 1 < n) : ¬ IsUnit ((n : ℕ) : 𝓞 K) := by
  rintro ⟨u, hu⟩
  have hb : ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * ((n : ℕ) : 𝓞 K) = 1 := by rw [← hu]; simp
  have h2 := congrArg (fun z : 𝓞 K => (z : K)) hb
  push_cast at h2
  have hint : IsIntegral ℤ (algebraMap ℚ K ((n : ℚ)⁻¹)) := by
    have : algebraMap ℚ K ((n : ℚ)⁻¹) = (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) := by
      rw [map_inv₀, map_natCast]
      exact (eq_inv_of_mul_eq_one_left (by simpa using h2)).symm
    rw [this]; exact RingOfIntegers.isIntegral_coe _
  have hq : IsIntegral ℤ ((n : ℚ)⁻¹) :=
    (isIntegral_algebraMap_iff (B := K)).mp hint
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  simp only [eq_intCast] at hz
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have h3 : ((z * n : ℤ) : ℚ) = 1 := by push_cast; rw [hz]; field_simp
  have h4 : z * (n : ℤ) = 1 := by exact_mod_cast h3
  have := Int.eq_one_of_mul_eq_one_left (by positivity) h4
  omega

theorem exists_over (n : ℕ) (hn : 1 < n) : ∃ P : Pl K, ((n : ℕ) : 𝓞 K) ∈ P.asIdeal := by
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {((n : ℕ) : 𝓞 K)})
    (by rw [Ne, Ideal.span_singleton_eq_top]; exact natCast_not_unit n hn)
  have hmem : ((n : ℕ) : 𝓞 K) ∈ M := hle (Ideal.mem_span_singleton_self _)
  have hne : M ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hmem
    have : (n : ℕ) = 0 := by exact_mod_cast hmem
    omega
  exact ⟨⟨M, hM.isPrime, hne⟩, hmem⟩

variable [IsCMField K]

noncomputable def cc : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv (IsCMField.complexConj K).toRingEquiv

theorem cc_coe (a : 𝓞 K) : ((cc a : 𝓞 K) : K) = IsCMField.complexConj K (a : K) := rfl

noncomputable def cp (P : Pl K) : Pl K where
  asIdeal := P.asIdeal.comap (cc (K := K))
  isPrime := inferInstance
  ne_bot := by
    intro h
    apply P.ne_bot
    rw [eq_bot_iff]
    intro a ha
    have : (cc (K := K)).symm a ∈ P.asIdeal.comap (cc (K := K)) := by
      rw [Ideal.mem_comap, RingEquiv.apply_symm_apply]; exact ha
    rw [h, Ideal.mem_bot] at this
    rw [Ideal.mem_bot]
    simpa using congrArg (cc (K := K)) this

theorem mem_conjPrime_iff (P : Pl K) (a : 𝓞 K) : a ∈ (cp P).asIdeal ↔ cc a ∈ P.asIdeal := Iff.rfl

variable (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [Algebra k K] [Algebra.IsQuadraticExtension k K]

theorem fix (y : k) : IsCMField.complexConj K (algebraMap k K y) = algebraMap k K y := by
  rw [IsCMField.complexConj_eq_self_iff]
  have := (CMExtension.equivMaximalRealSubfield k K y).2
  rwa [CMExtension.equivMaximalRealSubfield_apply] at this

theorem under_cp_eq_under (P : Pl K) : (cp P).under (𝓞 k) = P.under (𝓞 k) := by
  apply HeightOneSpectrum.ext
  ext y
  change cc (algebraMap (𝓞 k) (𝓞 K) y) ∈ P.asIdeal ↔ algebraMap (𝓞 k) (𝓞 K) y ∈ P.asIdeal
  have : cc (algebraMap (𝓞 k) (𝓞 K) y) = algebraMap (𝓞 k) (𝓞 K) y := by
    apply RingOfIntegers.ext
    rw [cc_coe, GeneralLinearForms.Proofs₂.TowerIntegers.coe_algebraMap, fix]
  rw [this]

end

end GeneralLinearForms.Proofs₂.UnitRootOfUnityCongruence
