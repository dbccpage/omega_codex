import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.HeightOneKernelStatements
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeriesNormality.NonzeroResidueSeries
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.FA
open MvPowerSeries ArtinGaloisProofs.TensorReducedPrincipalKernel

theorem coprimeKernelReducedOfFaithful_holds : CoprimeKernelReducedOfFaithful := by
  intro hred O W _ _ _ _ _ _ _ _ _ _ f hf d T _ _ _ _ hK hg
  obtain ⟨g, hgK, hgm⟩ := hg
  obtain ⟨e, he⟩ := exists_coeff g hgm
  cases d with
  | zero =>
    exfalso
    have he0 : e = 0 := by ext i; exact i.elim0
    subst he0
    have hu : IsUnit g := by
      rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply]
      by_contra h; exact he ((IsLocalRing.mem_maximalIdeal _).2 h)
    have := hu.map (algebraMap _ T)
    rw [RingHom.mem_ker.1 hgK] at this
    exact not_isUnit_zero this
  | succ n =>
    letI : Algebra (MvPowerSeries (Fin (n+1)) O) (MvPowerSeries (Fin (n+1)) W) := (MvPowerSeries.map f).toAlgebra
    obtain ⟨M, hM⟩ := res_ne n g e he
    obtain ⟨P, u, H⟩ := PowerSeries.exists_isWeierstrassFactorization hM
    let α : MvPowerSeries (Fin (n+1)) O ≃+* PowerSeries (MvPowerSeries (Fin n) O) :=
      (sig O n M).trans (finSuccEquiv O n).toRingEquiv
    let β : MvPowerSeries (Fin (n+1)) W ≃+* PowerSeries (MvPowerSeries (Fin n) W) :=
      (sig W n M).trans (finSuccEquiv W n).toRingEquiv
    have hαg : α g = P * u := H.eq_mul
    have hc : ∀ a, β (algebraMap (MvPowerSeries (Fin (n+1)) O) (MvPowerSeries (Fin (n+1)) W) a) =
        PowerSeries.map (MvPowerSeries.map f) (α a) := by
      intro a
      change finSuccEquiv W n (sig W n M (map f a)) = _
      rw [← map_sig, finSuccEquiv_map_mvPowerSeries]; rfl
    have hT : algebraMap _ T (α.symm (P : PowerSeries (MvPowerSeries (Fin n) O))) = 0 := by
      obtain ⟨v, hv⟩ := H.isUnit
      have : (P : PowerSeries (MvPowerSeries (Fin n) O)) = α g * ((v⁻¹ : (PowerSeries (MvPowerSeries (Fin n) O))ˣ) : PowerSeries (MvPowerSeries (Fin n) O)) := by rw [hαg, ← hv, mul_assoc, Units.mul_inv, mul_one]
      rw [this, map_mul, RingEquiv.symm_apply_apply, map_mul, RingHom.mem_ker.1 hgK, zero_mul]
    have hP' := dist_map f hf n H.isDistinguishedAt
    obtain ⟨F, hF⟩ := inj_exists (MvPowerSeries.map f) α β hc P H.isDistinguishedAt hP' hT
    letI : Algebra (MvPowerSeries (Fin n) O) T :=
      ((algebraMap _ T).comp (α.symm.toRingHom.comp PowerSeries.C)).toAlgebra
    haveI : Module.Finite (MvPowerSeries (Fin n) O) T := fin_R α P H.isDistinguishedAt hT
    have hker := faith α P H.isDistinguishedAt hT g (by rintro rfl; exact hgm (zero_mem _))
      (RingHom.mem_ker.1 hgK) hK u H.isUnit hαg
    haveI := hred O W f hf n T hker
    exact isReduced_of_injective F hF

theorem principalKernelReducedOfFaithful_holds : PrincipalKernelReducedOfFaithful := by
  intro hred O W _ _ _ _ _ _ _ _ _ _ f hf d T _ _ _ _ hg
  obtain ⟨g, _, hker, hgm⟩ := hg
  refine coprimeKernelReducedOfFaithful_holds hred O W f hf d T ?_ ⟨g, by rw [hker]; exact Ideal.mem_span_singleton_self g, hgm⟩
  haveI : (RingHom.ker (algebraMap (MvPowerSeries (Fin d) O) T)).IsPrime := RingHom.ker_isPrime _
  have hmin : RingHom.ker (algebraMap (MvPowerSeries (Fin d) O) T) ∈
      (Ideal.span (({g} : Finset (MvPowerSeries (Fin d) O)) : Set (MvPowerSeries (Fin d) O))).minimalPrimes := by
    rw [Finset.coe_singleton, ← hker]
    exact ⟨⟨inferInstance, le_rfl⟩, fun _ hq _ => hq.2⟩
  simpa using Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin

end ArtinGalois.FA
