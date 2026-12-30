import Gln.ArtinConjecture.GaloisFields.Families.AxisTower.Statements
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.PowerSeries
set_option autoImplicit false
set_option maxHeartbeats 800000
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.F10_three
open ArtinGalois.Fam

theorem p_norm (B : Base) : ‖(B.p : DworkFamily.St.Ql B.p)‖ = (B.p : ℝ)⁻¹ := by
  have h := PadicAlgCl.norm_extends (p := B.p) (B.p : ℚ_[B.p])
  rw [map_natCast] at h
  rw [h, Padic.norm_p]

theorem rad_prime : ArtinGalois.Fam.F10_three.RadicalOfPIsPrime := by
  intro B c d
  obtain ⟨⟨hdom, hdvr, hc, -, hu, -⟩, -⟩ := ArtinGalois.Fam.coefficientRingProperties_holds B c
  have := hdvr
  have := hc
  set G := Multiplicative (Fin d → ℤ_[B.p])
  have hpm : ((B.p : c.O)) ∈ maximalIdeal c.O := by
    rw [mem_maximalIdeal, mem_nonunits_iff, hu]
    have e : (((B.p : c.O)) : DworkFamily.St.Ql B.p) = (B.p : DworkFamily.St.Ql B.p) := by simp
    rw [e, p_norm]
    have : (1 : ℝ) < B.p := by exact_mod_cast B.fp.out.one_lt
    exact ne_of_lt (inv_lt_one_of_one_lt₀ this)
  have hk : ((B.p : ResidueField c.O)) = 0 := by
    rw [← map_natCast (residue c.O)]; exact (residue_eq_zero_iff _).2 hpm
  have : ArtinSoluble.PComplete B.p (ResidueField c.O) := ArtinSoluble.PComplete.of_isNilpotent ⟨1, by simp [hk]⟩
  let π := ArtinSoluble.Iwasawa.mapCoeff G (residue c.O)
  have hprime : (RingHom.ker π).IsPrime := RingHom.ker_isPrime π
  suffices h : (Ideal.span {(B.p : ArtinSoluble.Iwasawa c.O G)}).radical = RingHom.ker π by rw [h]; exact hprime
  refine le_antisymm ((Ideal.IsPrime.radical_le_iff hprime).2 ?_) fun x hx => ?_
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast,
      ← map_natCast (algebraMap (ResidueField c.O) (ArtinSoluble.Iwasawa (ResidueField c.O) G)), hk, map_zero]
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible c.O
    have hfg : (RingHom.ker (residue c.O)).FG := (IsNoetherian.noetherian _)
    rw [ArtinSoluble.Iwasawa.ker_mapCoeff (p := B.p) _ hfg, ker_residue, hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton] at hx
    obtain ⟨y, rfl⟩ := hx
    have hp0 : (B.p : c.O) ≠ 0 := by
      intro h
      have := congrArg (fun o : c.O => (o : DworkFamily.St.Ql B.p)) h
      simp at this
      exact B.fp.out.ne_zero this
    obtain ⟨n, u, hn⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp0 hϖ
    refine ⟨n, Ideal.mem_span_singleton.2 ⟨algebraMap c.O _ (↑u⁻¹ : c.O) * y ^ n, ?_⟩⟩
    rw [mul_pow, ← map_pow, show ϖ ^ n = (↑u⁻¹ : c.O) * B.p by rw [hn, ← mul_assoc, Units.inv_mul, one_mul],
      map_mul, map_natCast]
    ring

end ArtinGaloisProofs.F10_three
