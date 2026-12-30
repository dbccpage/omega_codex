import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.CyclicExtension.CompletionFunctoriality
set_option autoImplicit false
open IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.r14_t
open ArtinGalois.ReciprocityTheoremAssembly

theorem hat_surj (hF : HatFinite) {A B : Type} [CommRing A] [CommRing B] [IsNoetherianRing A] (g : A →+* B)
    (hg : Function.Surjective g) (𝔞 : Ideal A) [𝔞.IsPrime] (𝔟 : Ideal B) [𝔟.IsPrime] (F : Hat 𝔞 →+* Hat 𝔟)
    (hFm : IsHatMap g 𝔞 𝔟 F) : Function.Surjective F := by
  letI := g.toAlgebra
  haveI : Module.Finite A B := RingHom.Finite.of_surjective g hg
  have hcl := ((hF A B 𝔞).1 𝔟 F hFm).2.1
  have hle : Subring.closure (Set.range F ∪ Set.range (toHat 𝔟)) ≤ F.range := by
    rw [Subring.closure_le]
    rintro _ (⟨z, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨z, rfl⟩
    · obtain ⟨c, rfl⟩ := hg a
      exact ⟨toHat 𝔞 c, hFm.2 c⟩
  intro y
  exact hle (hcl ▸ Subring.mem_top y)

theorem unit_mk {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) (hI : I ≠ ⊤) (x : R) :
    IsUnit (Ideal.Quotient.mk I x) ↔ IsUnit x := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  by_contra hx
  obtain ⟨y, hy⟩ := h.exists_right_inv
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at hy
  have h1 : x * z - 1 ∈ maximalIdeal R := le_maximalIdeal hI hy
  have h2 : x * z ∈ maximalIdeal R := Ideal.mul_mem_right _ _ ((mem_maximalIdeal _).2 hx)
  have := sub_mem h2 h1
  simp at this

theorem quot_ker (hF : HatFinite) {A B : Type} [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    (d : A →+* B) (hd : Function.Surjective d) (𝔟 : Ideal B) [𝔟.IsPrime] (ψ : Hat (𝔟.comap d) →+* Hat 𝔟)
    (hψ : IsHatMap d _ _ ψ) (I : Ideal (Hat (𝔟.comap d))) (hI : I = (RingHom.ker d).map (toHat _))
    (hdom : IsDomain (Hat (𝔟.comap d) ⧸ I)) : RingHom.ker ψ ≤ I := by
  set 𝔞 := 𝔟.comap d
  have hc := ArtinGaloisProofs.LocalCompletionUniversal.completion_isCompleteNoetherianLocal 𝔞
  obtain ⟨hN, hL, hC⟩ := hc
  have hItop : I ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
  haveI : IsLocalRing (Hat 𝔞 ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  haveI : IsPrecomplete (maximalIdeal (Hat 𝔞)) (Hat 𝔞) := inferInstance
  haveI hRC : IsAdicComplete (maximalIdeal (Hat 𝔞 ⧸ I)) (Hat 𝔞 ⧸ I) :=
    ArtinGaloisProofs.FrameExistenceUniqueness.complete_of_finite (S := Hat 𝔞) (T := Hat 𝔞 ⧸ I) ArtinGalois.ReciprocityTheoremAssembly.hatBasic_holds hF
  have hR : IsCompleteNoetherianLocal₆ (Hat 𝔞 ⧸ I) := ⟨inferInstance, inferInstance, hRC⟩
  have hkI : ∀ a ∈ RingHom.ker d, ((Ideal.Quotient.mk I).comp (toHat 𝔞)) a = 0 := by
    intro a ha
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, hI]
    exact Ideal.mem_map_of_mem _ ha
  let g : B →+* Hat 𝔞 ⧸ I := (Ideal.Quotient.lift (RingHom.ker d) _ hkI).comp
    (RingHom.quotientKerEquivOfSurjective hd).symm.toRingHom
  have hg : ∀ a, g (d a) = Ideal.Quotient.mk I (toHat 𝔞 a) := by
    intro a
    have : (RingHom.quotientKerEquivOfSurjective hd).symm (d a) = Ideal.Quotient.mk _ a := by
      rw [RingEquiv.symm_apply_eq]; rfl
    simp only [g, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, this,
      Ideal.Quotient.lift_mk]
  have hgu : ∀ b, IsUnit (g b) ↔ b ∉ 𝔟 := by
    intro b
    obtain ⟨a, rfl⟩ := hd b
    rw [hg, unit_mk I hItop, ArtinGaloisProofs.LocalCompletionUniversal.unit_iff]
    rfl
  obtain ⟨G, ⟨hG1, hG2⟩, -⟩ := ArtinGaloisProofs.LocalCompletionUniversal.univ 𝔟 hR g hgu
  have hmk : IsLocalHom (Ideal.Quotient.mk I) := ⟨fun x hx => (unit_mk I hItop x).1 hx⟩
  have key : G.comp ψ = Ideal.Quotient.mk I := by
    haveI := hψ.1
    refine ArtinGaloisProofs.LocalCompletionUniversal.ext_hom 𝔞 _ _ fun a => ?_
    rw [RingHom.comp_apply, hψ.2, hG2, hg]
  intro x hx
  rw [RingHom.mem_ker] at hx
  have := RingHom.congr_fun key x
  rw [RingHom.comp_apply, hx, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at this
  exact this

theorem etale_equiv {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A] (φ : R ≃+* R') [Algebra R' A]
    (Q : Ideal A) [Q.IsPrime] (h : Algebra.IsEtaleAt R' Q) :
    letI := ((algebraMap R' A).comp φ.toRingHom).toAlgebra; Algebra.IsEtaleAt R Q := by
  letI : Algebra R A := ((algebraMap R' A).comp φ.toRingHom).toAlgebra
  letI : Algebra R R' := φ.toRingHom.toAlgebra
  haveI : IsScalarTower R R' A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R R' (Localization.AtPrime Q) := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply R A (Localization.AtPrime Q),
      IsScalarTower.algebraMap_apply R' A (Localization.AtPrime Q)]
    rfl
  haveI : Algebra.FormallyEtale R R' :=
    Algebra.FormallyEtale.of_equiv (AlgEquiv.ofRingEquiv (f := φ) (fun _ => rfl))
  exact Algebra.FormallyEtale.comp R R' (Localization.AtPrime Q)

end ArtinGaloisProofs.r14_t
