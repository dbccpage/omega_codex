import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConductorOnSupport.Reduction
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConductorCarrier

theorem mem_pow_of_val {k : Type} [Field k] [NumberField k] (v : RamanujanSelberg.Pl k) (L e : ℕ)
    (h : Valued.v (L : v.adicCompletion k) ≤ WithZero.exp (-(e : ℤ))) : (L : 𝓞 k) ∈ v.asIdeal ^ e := by
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := k),
    ← HeightOneSpectrum.valuedAdicCompletion_eq_valuation]
  simpa using h

theorem norm_span (k : Type) [Field k] [NumberField k] (L : ℕ) :
    Ideal.absNorm (Ideal.span ({(L : 𝓞 k)} : Set (𝓞 k))) = L ^ Module.finrank ℚ k := by
  rw [Ideal.absNorm_span_singleton]
  have : (L : 𝓞 k) = algebraMap ℤ (𝓞 k) (L : ℤ) := by simp
  rw [this, Algebra.norm_algebraMap, RingOfIntegers.rank]
  simp [Int.natAbs_pow]

theorem norm : ArtinGalois.AutomorphicHeckeAnalysis.CCNorm := by
  intro k _ L C0 c e hL he hc
  set I : Ideal (𝓞 k) := Ideal.span {(L : 𝓞 k)} with hI
  have hL' : (L : 𝓞 k) ≠ 0 := by exact_mod_cast hL.ne'
  have hI0 : I ≠ ⊥ := by rw [hI, Ne, Ideal.span_singleton_eq_bot]; exact hL'
  let m : RamanujanSelberg.Pl k → ℕ := fun v => multiplicity v.asIdeal I
  have hem : ∀ v, e v ≤ m v := by
    intro v
    have h1 : I ≤ v.asIdeal ^ e v := by
      rw [hI, Ideal.span_singleton_le_iff_mem]; exact mem_pow_of_val v L (e v) (he v)
    have h2 := HeightOneSpectrum.multiplicity_le_of_ideal_ge v h1 hI0
    rwa [multiplicity_pow_self_of_prime v.prime] at h2
  set T := (Ideal.finite_factors hI0).toFinset with hT
  have hm0 : ∀ v, v ∉ T → m v = 0 := by
    intro v hv
    simp only [hT, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv
    exact multiplicity_eq_zero_of_not_dvd hv
  have hq1 : ∀ v : RamanujanSelberg.Pl k, 1 ≤ RamanujanSelberg.q v := by
    intro v
    unfold RamanujanSelberg.q
    have : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hsupp : Function.mulSupport (fun v => RamanujanSelberg.q v ^ c v) ⊆ T := by
    intro v hv
    by_contra h
    apply hv
    have : c v = 0 := by have := hc v; have := hem v; rw [hm0 v h] at this; nlinarith
    simp [this]
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp]
  have hIprod : I = ∏ v ∈ T, v.asIdeal ^ m v := by
    conv_lhs => rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hI0]
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    by_contra h
    exact hv (by simp [m, hm0 v h])
  have hnorm : ((Ideal.absNorm I : ℕ) : ℝ) = ∏ v ∈ T, RamanujanSelberg.q v ^ m v := by
    rw [hIprod, map_prod]
    push_cast
    simp [map_pow, RamanujanSelberg.q]
  calc ∏ v ∈ T, RamanujanSelberg.q v ^ c v ≤ ∏ v ∈ T, (RamanujanSelberg.q v ^ m v) ^ C0 := by
        refine Finset.prod_le_prod₀ (fun v _ => by have := hq1 v; positivity) fun v _ => ?_
        rw [← pow_mul]
        exact pow_le_pow_right₀ (hq1 v) (by have := hc v; have := hem v; nlinarith)
    _ = ((Ideal.absNorm I : ℕ) : ℝ) ^ C0 := by rw [hnorm, Finset.prod_pow]
    _ = (L : ℝ) ^ ((C0 * Module.finrank ℚ k : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, hI, norm_span]
        push_cast
        ring

end ArtinGaloisProofs.ConductorCarrier
