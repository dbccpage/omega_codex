import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.Statement
import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.DerivativeConductor
import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.PrimitiveElement
import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.CompletionGenerator
import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.QuotientReduced
import Gln.ArtinConjecture.GaloisFields.Algebra.CompletedLocalRings.Generation
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinGaloisProofs.ConductorAdjoinRoot
open Polynomial IsLocalRing ArtinGalois.ReciprocityTheoremAssembly ArtinGaloisProofs.AdicCompletionFacts

theorem charZero_mvPowerSeries (O : Type) [CommRing O] [CharZero O] (k : ℕ) : CharZero (MvPowerSeries (Fin k) O) :=
  charZero_of_injective_ringHom (f := (MvPowerSeries.C : O →+* MvPowerSeries (Fin k) O))
    (fun a b h => by simpa using congrArg MvPowerSeries.constantCoeff h)

theorem completedLocalRingNormal_of_normalisation (hHB : HatBasic) (hHF : HatFinite) (hE1 : NoetherNormalisationAtPrime) (hE2 : PowerSeriesCompletionNormal) (hRN : Red Not) (hRI : Red id)
    (hE4 : NormalOfFlatValuation) : CompletedLocalRingNormal := by
  intro p _ O _ _ m T _ _ 𝔓 _ hcov hp
  show IsDomain (Hat 𝔓) ∧ IsIntegrallyClosed (Hat 𝔓)
  obtain ⟨hTd, hTic, hTl, hTfin, hTinj⟩ := hcov
  haveI := hTd
  haveI := hTic
  haveI := hTl
  haveI := hTfin
  haveI : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing (MvPowerSeries (Fin m) O) T
  haveI := charZero_mvPowerSeries O m
  haveI : CharZero T := charZero_of_injective_algebraMap hTinj
  obtain ⟨n, g, J, hgfin, hginj, hcomap⟩ :=
    hE1 p O m T (algebraMap _ T) (RingHom.finite_algebraMap.2 hTfin) 𝔓 hp
  haveI := charZero_mvPowerSeries O n
  letI : Algebra (MvPowerSeries (Fin n) O) T := g.toAlgebra
  haveI : Module.Finite (MvPowerSeries (Fin n) O) T := hgfin
  haveI : IsDomain (MvPowerSeries (Fin n) O) := hginj.isDomain g
  obtain ⟨hSd, hSic⟩ := hE2 hHB p O n J (𝔓.comap g) hcomap
  obtain ⟨F, hF, -⟩ := (hHB T 𝔓).2.2.2.2.2 (MvPowerSeries (Fin n) O) g
  have hFinj : Function.Injective F := part_inj F hF hginj
  have hFfin : F.Finite := part_finite F hF
  have hcl := ((hHF (MvPowerSeries (Fin n) O) T (𝔓.comap g)).1 𝔓 F hF).2.1
  have hS : ∀ s : MvPowerSeries (Fin n) O, s ≠ 0 → toHat (𝔓.comap g) s ≠ 0 := fun s hs h =>
    hs ((hHB _ (𝔓.comap g)).2.1 inferInstance (h.trans (map_zero _).symm))
  obtain ⟨t0, f0, hf0, hdf0, hprim⟩ := exists_separable_primitive_element (S := MvPowerSeries (Fin n) O) (T := T) hginj
  have hgen := gen_poly F hF hS hcl t0 hprim
  have htf := tors_free F hF hginj
  have hmapev : ∀ h : (MvPowerSeries (Fin n) O)[X],
      (h.map (toHat (𝔓.comap g))).eval₂ F (toHat 𝔓 t0) = toHat 𝔓 (aeval t0 h) := by
    intro h
    rw [eval₂_map, aeval_def, hom_eval₂]
    rw [show (toHat 𝔓).comp (algebraMap (MvPowerSeries (Fin n) O) T) = F.comp (toHat (𝔓.comap g)) from
      RingHom.ext fun z => (hF.2 z).symm]
  haveI hAred : IsReduced (Hat 𝔓) := hRN p O m T (algebraMap _ T) (RingHom.finite_algebraMap.2 hTfin)
    (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) 𝔓 hp
  haveI := flat_hat 𝔓
  haveI : CharZero (Hat (𝔓.comap g)) := charZero_of_injective_ringHom ((hHB _ (𝔓.comap g)).2.1 inferInstance)
  letI : Algebra (Hat (𝔓.comap g)) (Hat 𝔓) := F.toAlgebra
  haveI : Module.Finite (Hat (𝔓.comap g)) (Hat 𝔓) := hFfin
  refine hE4 T (Hat 𝔓) (aeval t0 (derivative f0)) hdf0 ?_ ?_
  · intro x hx
    have := cond_main (R := Hat (𝔓.comap g)) (A := Hat 𝔓) htf (toHat 𝔓 t0) hgen
      (f0.map (toHat (𝔓.comap g))) (by rw [aeval_def]; exact (hmapev f0).trans (by rw [hf0, map_zero])) x hx
    rw [derivative_map, aeval_def, show eval₂ (algebraMap (Hat (𝔓.comap g)) (Hat 𝔓)) (toHat 𝔓 t0)
      ((derivative f0).map (toHat (𝔓.comap g))) = toHat 𝔓 (aeval t0 (derivative f0)) from hmapev _] at this
    rwa [IsScalarTower.algebraMap_apply T (Hat 𝔓) (FractionRing (Hat 𝔓))]
  · intro 𝔮 h𝔮 _
    haveI := h𝔮
    refine quot_reduced 𝔓 𝔮 fun hle _ => ?_
    have h𝔮top : 𝔮 ≠ ⊤ := h𝔮.ne_top
    haveI : IsLocalRing (T ⧸ 𝔮) := IsLocalRing.of_surjective' (Ideal.Quotient.mk 𝔮) Ideal.Quotient.mk_surjective
    have hfin : ((Ideal.Quotient.mk 𝔮).comp (algebraMap (MvPowerSeries (Fin m) O) T)).Finite :=
      RingHom.Finite.comp (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective)
        (RingHom.finite_algebraMap.2 hTfin)
    have hpm : ((p : ℕ) : T ⧸ 𝔮) ∈ 𝔓.map (Ideal.Quotient.mk 𝔮) := by
      rw [← map_natCast (Ideal.Quotient.mk 𝔮)]; exact Ideal.mem_map_of_mem _ hp
    by_cases hp0 : ((p : ℕ) : T ⧸ 𝔮) = 0
    · exact hRI p O m (T ⧸ 𝔮) _ hfin hp0 _ hpm
    · exact hRN p O m (T ⧸ 𝔮) _ hfin hp0 _ hpm
end ArtinGaloisProofs.ConductorAdjoinRoot
