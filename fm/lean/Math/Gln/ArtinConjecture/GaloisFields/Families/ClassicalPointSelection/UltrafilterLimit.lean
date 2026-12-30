import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointSelection.GroupRingContinuity
import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.ClassicalPoints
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

theorem ulim {R T : Type} [CommRing R] [CommRing T] [Algebra R T] (I : Ideal R) [IsPrecomplete I T]
    (hfin : ∀ k : ℕ, Finite (T ⧸ (I ^ k • ⊤ : Submodule R T))) (s : ℕ → T) :
    ∃ e : T, ∀ k : ℕ, ∀ᶠ m in NatHyperfilter₂, s m - e ∈ (I ^ k • ⊤ : Submodule R T) := by
  have hc : ∀ k : ℕ, ∃ c : T, ∀ᶠ m in NatHyperfilter₂, s m - c ∈ (I ^ k • ⊤ : Submodule R T) := by
    intro k
    have := hfin k
    obtain ⟨q, hq⟩ := Ultrafilter.eventually_exists_iff.1
      (Eventually.of_forall (f := ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ))
        (p := fun m => ∃ q : T ⧸ (I ^ k • ⊤ : Submodule R T), Submodule.Quotient.mk (s m) = q) fun m => ⟨_, rfl⟩)
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨c, hq.mono fun m hm => (Submodule.Quotient.eq _).1 hm⟩
  choose c hc using hc
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) c fun {i j} hij => by
    rw [SModEq.sub_mem]
    obtain ⟨m, h1, h2⟩ := ((hc i).and (hc j)).exists
    have h2' : s m - c j ∈ (I ^ i • ⊤ : Submodule R T) :=
      Submodule.smul_mono_left (Ideal.pow_le_pow_right hij) h2
    simpa using sub_mem h2' h1
  refine ⟨L, fun k => (hc k).mono fun m hm => ?_⟩
  have := hL k
  rw [SModEq.sub_mem] at this
  simpa using add_mem hm this

theorem smul_top_le {R T : Type} [CommRing R] [CommRing T] [Algebra R T] [IsLocalRing R] [IsLocalRing T]
    [IsLocalHom (algebraMap R T)] (M : Ideal T) (hM : M.IsMaximal) (k : ℕ) (t : T)
    (ht : t ∈ ((maximalIdeal R) ^ k • ⊤ : Submodule R T)) : t ∈ M ^ k := by
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow] at ht
  rw [IsLocalRing.eq_maximalIdeal hM]
  exact Ideal.pow_right_mono (map_maximalIdeal_le _) k ht

theorem lim_of (hC : ArtinGalois.Fam.CharacterContinuity.PAxCont) (hFr : ArtinGalois.Fam.CharacterContinuity.PAxFrob) : ArtinGalois.Fam.F12_one.P_lim := by
  unfold ArtinGalois.Fam.F12_one.P_lim
  intro _ hUp hO hS hFk hE h8b h0 B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hSd hSd' hOm hBC hSpl
  have hKK : D.K ≤ D'.K := Y.hK ▸ le_sup_left
  have hRot : A.Rot D'.K := by
    refine ⟨(show B.E ⊔ D.F ≤ D.K from sup_le D.hEK D.hFK).trans hKK, ?_⟩
    obtain ⟨g, hg, h1, h2⟩ := A'.onto 1 1 (Or.inl rfl)
    obtain ⟨-, hω, hcc, -⟩ := Y.same
    exact ⟨g, hg, hcc ▸ h1, hω ▸ h2⟩
  obtain ⟨w, P, g, e0, hnull, hPg, he0, hlim⟩ := h8b B D A c hSd.2.2.1 D'.K hRot
  have hC' := hC hUp hO hS hFk B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hSd hSd' hOm hBC
  have hF' := hFr hUp hO hS hFk B D D' c A A' f Y 𝔊 φ0 𝓕0 a 𝔊' φ0' 𝓕' t0 hSd hSd' hOm hBC w P g hnull hPg
  obtain ⟨H, C, rfl, h0', -⟩ := hUp.spec B D' c 𝔊' 𝓕'.ok.1 𝓕'.can
  obtain ⟨-, -, -, -, -, hfinT, -, hlocT, -⟩ := (hFk B D' c H C 𝓕'.can h0').2 φ0' 𝓕'
  have : Module.Finite (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT := hfinT
  have : IsLocalRing 𝓕'.TT := hlocT
  obtain ⟨⟨hdom, hdvr, hcomp, hres, -⟩, -⟩ := hO B c
  obtain ⟨hzp, -⟩ := ArtinGaloisProofs.f6_65.weightGroup_isFiniteZpModule_and_torsionFree D'
  obtain ⟨hnoe, -, hpc⟩ := ArtinGaloisProofs.f6_65.coefficientRing_noetherian_normal_complete c
  have hfp : Fact B.p.Prime := B.fp
  have : IsNoetherianRing (WeightDiamondIwasawaAlgebra D' c) := inferInstance
  have : IsLocalRing (WeightDiamondIwasawaAlgebra D' c) := inferInstance
  have : IsAdicComplete (maximalIdeal (WeightDiamondIwasawaAlgebra D' c)) (WeightDiamondIwasawaAlgebra D' c) := inferInstance
  have hlh : IsLocalHom (ArtinSoluble.Iwasawa.aug c.O (WeightGroup D' × Dg D')).toRingHom :=
    ⟨fun a h => (ArtinSoluble.Iwasawa.isUnit_iff a).2 h⟩
  have hrf : Finite (ResidueField (WeightDiamondIwasawaAlgebra D' c)) :=
    Finite.of_injective _ (ResidueField.map (ArtinSoluble.Iwasawa.aug c.O (WeightGroup D' × Dg D')).toRingHom).injective
  have : Finite (WeightDiamondIwasawaAlgebra D' c ⧸ maximalIdeal (WeightDiamondIwasawaAlgebra D' c)) := hrf
  have : IsAdicComplete (maximalIdeal (WeightDiamondIwasawaAlgebra D' c)) 𝓕'.TT := ArtinGaloisProofs.AdicCompleteApproximation.isAdicComplete_of_finite _ _
  have : FaithfulSMul (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (ArtinGaloisProofs.F8_cen.alg_inj 𝓕')
  have : IsLocalHom (algebraMap (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT) := Algebra.IsIntegral.isLocalHom _ _
  have hfk : ∀ k : ℕ, Finite (𝓕'.TT ⧸ ((maximalIdeal (WeightDiamondIwasawaAlgebra D' c)) ^ k • ⊤ : Submodule (WeightDiamondIwasawaAlgebra D' c) 𝓕'.TT)) := fun k => by
    have := Ideal.finite_quotient_pow (IsNoetherian.noetherian (maximalIdeal (WeightDiamondIwasawaAlgebra D' c))) k
    exact Module.finite_of_finite (WeightDiamondIwasawaAlgebra D' c ⧸ maximalIdeal (WeightDiamondIwasawaAlgebra D' c) ^ k)
  obtain ⟨e, he⟩ := ulim (maximalIdeal (WeightDiamondIwasawaAlgebra D' c)) hfk (fun m => Eof D'.N (𝓕'.FamilyHeckePolynomial fun _ => w m))
  have heM : ∀ M : Ideal 𝓕'.TT, M.IsMaximal → ∀ k : ℕ,
      ∀ᶠ m in NatHyperfilter₂, Eof D'.N (𝓕'.FamilyHeckePolynomial fun _ => w m) - e ∈ M ^ k :=
    fun M hM k => (he k).mono fun m hm => smul_top_le M hM k _ hm
  refine ⟨w, e, hnull, ?_, heM⟩
  have h1 := hC' _ e heM
  have h3 : IsIwasawaUltralimit B.p (fun m => a.α (t0 (Eof D'.N (𝓕'.FamilyHeckePolynomial fun _ => w m)))) e0 := fun U k =>
    ((hlim U k).and hF').mono fun m hm => by dsimp only at hm ⊢; rw [hm.2]; exact hm.1
  have heq : a.α (t0 e) = e0 := ArtinGaloisProofs.F8R_S.iwLim_unique (ArtinGaloisProofs.F8R_S.ok_of_coefficientRingProperties hO c).fin h1 h3
  intro hmem
  apply he0
  rw [← heq]
  exact hmem

end ArtinGaloisProofs.CharacterContinuity
