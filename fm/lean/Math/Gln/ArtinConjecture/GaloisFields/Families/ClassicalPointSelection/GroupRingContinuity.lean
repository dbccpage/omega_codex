import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointSelection.ContinuityStatement
import Gln.ArtinConjecture.GaloisFields.Families.Bases.WeightGroup
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.UltrafilterLimits
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.LimitMap
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix IsLocalRing
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.CharacterContinuity
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)

theorem nil_of_finite {T Q : Type} [CommRing T] [IsLocalRing T] [CommRing Q] [Finite Q] (ψ : T →+* Q) (t : T)
    (ht : t ∈ maximalIdeal T) : IsNilpotent (ψ t) := by
  rw [← mem_nilradical, nilradical_eq_sInf]
  refine Submodule.mem_sInf.2 fun (P : Ideal Q) (hP : P.IsPrime) => ?_
  have hc : (P.comap ψ).IsPrime := Ideal.comap_isPrime ψ P
  have : Finite (Q ⧸ P) := Finite.of_surjective _ Ideal.Quotient.mk_surjective
  have : Finite (T ⧸ P.comap ψ) := Finite.of_injective _ (Ideal.quotientMap_injective (I := P) (f := ψ))
  have hmax : (P.comap ψ).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (T ⧸ P.comap ψ))
  have : t ∈ P.comap ψ := by rw [IsLocalRing.eq_maximalIdeal hmax]; exact ht
  exact this

theorem rad_level {T : Type} [CommRing T] [IsLocalRing T] [IsNoetherianRing T] {p : ℕ} {O G : Type} [CommRing O]
    [CommGroup G] [TopologicalSpace G] [ArtinSoluble.IsFiniteZpModule p G] (hO : ArtinGaloisProofs.F8R_S.IsPCompleteWithFiniteQuotients p O) (φ : T →+* ArtinSoluble.Iwasawa O G)
    (U : OpenSubgroup G) (k : ℕ) :
    ∃ K : ℕ, ∀ t ∈ maximalIdeal T ^ K, ArtinSoluble.Iwasawa.proj U (φ t) ∈ Ideal.span {((p : ArtinSoluble.Iwasawa.Level O U)) ^ k} := by
  have : Finite (O ⧸ Ideal.span {(p : O) ^ k}) := hO.2 k
  have := ArtinGaloisProofs.F8R_S.finite_level (p := p) U
  let ψ : T →+* MonoidAlgebra (O ⧸ Ideal.span {(p : O) ^ k}) (G ⧸ U.toSubgroup) :=
    (MonoidAlgebra.mapRingHom _ (Ideal.Quotient.mk _)).comp ((ArtinSoluble.Iwasawa.proj U).toRingHom.comp φ)
  have : Finite (MonoidAlgebra (O ⧸ Ideal.span {(p : O) ^ k}) (G ⧸ U.toSubgroup)) :=
    Finite.of_injective (fun x (g : G ⧸ U.toSubgroup) => x.coeff g)
      (fun x y h => MonoidAlgebra.coeff_injective (Finsupp.ext fun g => congrFun h g))
  have hker : ∀ t, ψ t = 0 → ArtinSoluble.Iwasawa.proj U (φ t) ∈ Ideal.span {((p : ArtinSoluble.Iwasawa.Level O U)) ^ k} :=
    fun t h => ArtinGaloisProofs.F8R_S.mem_span_level.2 fun g => by
      have h2 := congrArg (fun x => x.coeff g) h
      simp only [ψ, RingHom.comp_apply, MonoidAlgebra.coeff_mapRingHom] at h2
      exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using h2)
  have hrad : maximalIdeal T ≤ (RingHom.ker ψ).radical := fun t ht => by
    obtain ⟨n, hn⟩ := nil_of_finite ψ t ht
    exact ⟨n, by rw [RingHom.mem_ker, map_pow, hn]⟩
  obtain ⟨K, hK⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian _)
  exact ⟨K, fun t ht => hker t (hK ht)⟩

theorem pAxCont : ArtinGalois.Fam.CharacterContinuity.PAxCont := by
  unfold ArtinGalois.Fam.CharacterContinuity.PAxCont ForallCyclicExtensionSetting
  intro _ hUp hO hS hFk B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hSd hSd' hOm hBC s e hs
  obtain ⟨H, C, rfl, h0', -⟩ := hUp.spec B D' c 𝔊' 𝓕'.ok.1 𝓕'.can
  obtain ⟨-, -, -, -, -, hfinT, -, hlocT, -⟩ := (hFk B D' c H C 𝓕'.can h0').2 φ0' 𝓕'
  have : Module.Finite (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT := hfinT
  have : IsLocalRing 𝓕'.TT := hlocT
  obtain ⟨⟨hdom, hdvr, hcomp, hres, -⟩, -⟩ := hO B c
  obtain ⟨hzp, -⟩ := ArtinGaloisProofs.f6_65.weightGroup_isFiniteZpModule_and_torsionFree D'
  obtain ⟨hnoe, -, hpc⟩ := ArtinGaloisProofs.f6_65.coefficientRing_noetherian_normal_complete c
  have hfp : Fact B.p.Prime := B.fp
  have : IsNoetherianRing (WeightDiamondIwasawaAlgebra D' c) := inferInstance
  have : IsNoetherianRing 𝓕'.TT :=
    isNoetherian_of_tower (WeightDiamondIwasawaAlgebra D' c) (isNoetherian_of_isNoetherianRing_of_finite (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT)
  have hzW : ArtinSoluble.IsFiniteZpModule B.p A.Wax := inferInstance
  intro U k
  obtain ⟨K, hK⟩ := rad_level (ArtinGaloisProofs.F8R_S.ok_of_coefficientRingProperties hO c).fin (a.α.comp t0) U k
  filter_upwards [hs (maximalIdeal 𝓕'.TT) inferInstance K] with m hm
  simpa [map_sub] using hK _ hm

end ArtinGaloisProofs.CharacterContinuity
