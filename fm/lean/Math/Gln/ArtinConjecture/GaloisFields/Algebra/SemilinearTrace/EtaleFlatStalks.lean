import Gln.ArtinConjecture.GaloisFields.Algebra.TwistedTrace.FreenessStatements
import Gln.ForMathlib.Compatibility.MemLp

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

namespace ArtinGaloisProofs.SemilinearTraceFreeCase

theorem local_props (B : Type) [CommRing B] [IsNoetherianRing B] (I : Ideal B) [I.IsPrime]
    (𝒜 : Type) [CommRing 𝒜] [Algebra B 𝒜] [Module.Finite B 𝒜]
    (het : ∀ (Q : Ideal 𝒜) [Q.IsPrime], Q.comap (algebraMap B 𝒜) = I → Algebra.IsEtaleAt B Q)
    (BI : Type) [CommRing BI] [Algebra B BI] [IsLocalization.AtPrime BI I]
    (AI : Type) [CommRing AI] [Algebra 𝒜 AI] [Algebra BI AI] [Algebra B AI] [IsScalarTower B 𝒜 AI]
    [IsScalarTower B BI AI] [IsLocalization (Algebra.algebraMapSubmonoid 𝒜 I.primeCompl) AI]
    (Q : Ideal AI) [Q.IsPrime] (hQ : Q.comap (algebraMap BI AI) = I.map (algebraMap B BI)) :
    Algebra.FormallyEtale BI (Localization.AtPrime Q) ∧ Module.Flat BI (Localization.AtPrime Q) := by
  classical
  haveI : IsLocalRing BI := IsLocalization.AtPrime.isLocalRing BI I
  set Q' : Ideal 𝒜 := Q.comap (algebraMap 𝒜 AI) with hQ'def
  have hQ' : Q'.comap (algebraMap B 𝒜) = I := by
    rw [hQ'def, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq B 𝒜 AI, IsScalarTower.algebraMap_eq B BI AI,
      ← Ideal.comap_comap, hQ, IsLocalization.AtPrime.map_eq_maximalIdeal I BI]
    exact IsLocalization.AtPrime.comap_maximalIdeal BI I
  haveI := het Q' hQ'
  haveI : Algebra.FinitePresentation B 𝒜 := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨f, hf, hfe⟩ := Algebra.exists_etale_of_isEtaleAt (R := B) Q'
  let Q2 : Ideal (Localization.Away f) := Q'.map (algebraMap 𝒜 _)
  have hdisj : Disjoint (Submonoid.powers f : Set 𝒜) Q' := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    exact hf (Ideal.IsPrime.mem_of_pow_mem inferInstance k hk)
  haveI : Q2.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (M := Submonoid.powers f)
    (S := Localization.Away f) (I := Q') (hp := inferInstance) (hd := hdisj)
  have hQ2 : Q2.comap (algebraMap 𝒜 _) = Q' :=
    IsLocalization.comap_map_of_isPrime_disjoint (M := Submonoid.powers f)
      (S := Localization.Away f) (I := Q') (hI := inferInstance) (hM := hdisj)
  have tr : ∀ (J : Ideal 𝒜) [J.IsPrime], J = Q' → IsLocalization.AtPrime (Localization.AtPrime Q2) J →
      IsLocalization.AtPrime (Localization.AtPrime Q2) Q' := by
    intro J _ h; subst h; exact id
  haveI h1 : IsLocalization.AtPrime (Localization.AtPrime Q2) Q' := tr _ hQ2
    (IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (M := Submonoid.powers f)
      (T := Localization.AtPrime Q2) (p := Q2))
  haveI h2 : IsLocalization.AtPrime (Localization.AtPrime Q) Q' :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (M := Algebra.algebraMapSubmonoid 𝒜 I.primeCompl) (T := Localization.AtPrime Q) (p := Q)
  let eq : Localization.AtPrime Q2 ≃ₐ[𝒜] Localization.AtPrime Q := IsLocalization.algEquiv Q'.primeCompl _ _
  let eqB := eq.restrictScalars B
  haveI : Algebra.FormallyEtale B (Localization.AtPrime Q) := Algebra.FormallyEtale.of_equiv eqB
  haveI : Module.Flat B (Localization.AtPrime Q) := Module.Flat.of_linearEquiv eqB.symm.toLinearEquiv
  haveI : Algebra.FormallyEtale B BI := Algebra.FormallyEtale.of_isLocalization I.primeCompl
  refine ⟨Algebra.FormallyEtale.of_restrictScalars (R := B), ?_⟩
  exact (Module.flat_iff_of_isLocalization BI I.primeCompl (Localization.AtPrime Q)).mpr inferInstance

theorem free_main : ArtinGalois.FA.EtaleAlgebraLocallyFree := by
  intro B _ _ I _ 𝒜 _ _ _ het BI _ _ _ AI _ _ _ _ _ _ _
  haveI : IsLocalRing BI := IsLocalization.AtPrime.isLocalRing BI I
  haveI : IsNoetherianRing BI := IsLocalization.isNoetherianRing I.primeCompl BI inferInstance
  haveI hfin : Module.Finite BI AI := Module.Finite.of_isLocalization B 𝒜 I.primeCompl
  have hmax : ∀ (P : Ideal AI) [P.IsMaximal], P.comap (algebraMap BI AI) = I.map (algebraMap B BI) := by
    intro P _
    have : (P.comap (algebraMap BI AI)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal I BI]
    exact IsLocalRing.eq_maximalIdeal this
  haveI : Module.Flat BI AI := Module.flat_of_isLocalized_maximal (R := BI) (S := AI) (M := AI)
    (Mₚ := fun P _ => Localization.AtPrime P) (f := fun P _ => Algebra.linearMap AI (Localization.AtPrime P))
    (fun P _ => (local_props B I 𝒜 het BI AI P (hmax P)).2)
  exact ⟨Module.free_of_flat_of_isLocalRing, hfin, fun Q _ hQ => (local_props B I 𝒜 het BI AI Q hQ).1⟩

end ArtinGaloisProofs.SemilinearTraceFreeCase
