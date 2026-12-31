import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.FirstVariableCoefficient
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.FiniteFaithfulSubring
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.TensorReducedPrincipalKernel
open MvPowerSeries

theorem mem_max {O σ : Type} [CommRing O] [IsLocalRing O] (x : MvPowerSeries σ O) :
    x ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ O) ↔ constantCoeff x ∈ IsLocalRing.maximalIdeal O := by
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]

theorem exists_coeff {O σ : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (g : MvPowerSeries σ O)
    (hg : g ∉ (IsLocalRing.maximalIdeal O).map (C : O →+* MvPowerSeries σ O)) :
    ∃ e, coeff e g ∉ IsLocalRing.maximalIdeal O := by
  by_contra h
  push Not at h
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  rw [hϖ.maximalIdeal_eq] at h hg
  apply hg
  rw [Ideal.map_span, Set.image_singleton]
  choose c hc using fun e => Ideal.mem_span_singleton'.1 (h e)
  let c' : MvPowerSeries σ O := c
  refine Ideal.mem_span_singleton'.2 ⟨c', ?_⟩
  ext e
  rw [coeff_mul_C]; exact hc e

theorem dist_map {O W : Type} [CommRing O] [IsLocalRing O] [CommRing W] [IsLocalRing W] (f : O →+* W)
    (hf : (IsLocalRing.maximalIdeal O).map f = IsLocalRing.maximalIdeal W) (n : ℕ)
    {P : Polynomial (MvPowerSeries (Fin n) O)} (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal _)) :
    (P.map (MvPowerSeries.map f)).IsDistinguishedAt (IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) W)) := by
  refine ⟨⟨fun {i} hi => ?_⟩, hP.monic.map _⟩
  rw [hP.monic.natDegree_map] at hi
  rw [Polynomial.coeff_map, mem_max, constantCoeff_map, ← hf]
  exact Ideal.mem_map_of_mem _ ((mem_max _).1 (hP.mem hi))

theorem finSuccEquiv_map_mvPowerSeries {O W : Type} [CommRing O] [CommRing W] (f : O →+* W) (n : ℕ) (p : MvPowerSeries (Fin (n+1)) O) :
    finSuccEquiv W n (map f p) = PowerSeries.map (map f) (finSuccEquiv O n p) := by
  refine PowerSeries.ext fun k => MvPowerSeries.ext fun x => ?_
  rw [coeff_coeff_finSuccEquiv, PowerSeries.coeff_map, coeff_map, coeff_map, coeff_coeff_finSuccEquiv]

theorem res_ne {O : Type} [CommRing O] [IsLocalRing O] (n : ℕ) (g : MvPowerSeries (Fin (n+1)) O)
    (e : Fin (n+1) →₀ ℕ) (he : coeff e g ∉ IsLocalRing.maximalIdeal O) :
    ∃ M, (finSuccEquiv O n (sig O n M g)).map (IsLocalRing.residue (MvPowerSeries (Fin n) O)) ≠ 0 := by
  have hh : map (IsLocalRing.residue O) g ≠ 0 := by
    intro h0
    apply he
    rw [← IsLocalRing.residue_eq_zero_iff, ← coeff_map, h0, map_zero]
  obtain ⟨M, m, hm⟩ := key (IsLocalRing.ResidueField O) n _ hh
  refine ⟨M, fun h0 => hm ?_⟩
  have h1 := congrArg (PowerSeries.coeff m) h0
  rw [PowerSeries.coeff_map, map_zero, IsLocalRing.residue_eq_zero_iff, mem_max] at h1
  rw [← map_sig, coeff_map, IsLocalRing.residue_eq_zero_iff, ← rho_coeff]
  simpa [rho] using h1

end ArtinGaloisProofs.TensorReducedPrincipalKernel
