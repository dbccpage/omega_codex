import Gln.ArtinConjecture.GaloisFields.Statements.Families.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.Families.Bases.WeightGroup
import Gln.ArtinConjecture.GaloisFields.Algebra.PowerSeries.AdicApproximation
import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.ChevalleyLemma
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix IsLocalRing
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F8_cen
open ArtinGalois.Fam ArtinGalois.Fam.F8_cen
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)

section
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}

def IsApproximatedClassicalPoint (𝓕 : FamilyThroughAnchor 𝔊 φ0) (x : 𝓕.TT →+* Ql B.p) : Prop :=
  ∃ χ Fs, ∃ ρ : ℕ → Rep B.p 1, 𝓕.Appr χ x Fs ∧ ∀ᶠ n in NatHyperfilter₂, IsCentralCharacterAvatar B (Fs n) (ρ n)

theorem sep (𝓕 : FamilyThroughAnchor 𝔊 φ0)
    (fr : ∀ χ x Fs, 𝓕.Appr χ x Fs → ∃ ρ : ℕ → Rep B.p 1, ∀ᶠ n in NatHyperfilter₂, IsCentralCharacterAvatar B (Fs n) (ρ n))
    (hs : ∀ h : 𝓕.TT, h ≠ 0 → ∃ χ x Fs, 𝓕.Appr χ x Fs ∧ x h ≠ 0) (a b : 𝓕.TT)
    (h : ∀ x, IsApproximatedClassicalPoint 𝓕 x → x a = x b) : a = b := by
  by_contra hne
  obtain ⟨χ, x, Fs, hA, hx⟩ := hs (a - b) (sub_ne_zero.mpr hne)
  obtain ⟨ρ, hρ⟩ := fr χ x Fs hA
  exact hx (by rw [map_sub, h x ⟨χ, Fs, ρ, hA, hρ⟩, sub_self])

theorem maximalIdeal_le_span_small (𝓕 : FamilyThroughAnchor 𝔊 φ0) [IsLocalRing 𝓕.TT] : maximalIdeal 𝓕.TT ≤ Ideal.span {a | 𝓕.IsInMaximalIdeal a} :=
  fun a ha => Ideal.subset_span ((mem_maximalIdeal a).mp ha)

end

section
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}

theorem alg_inj (𝓕 : FamilyThroughAnchor 𝔊 φ0) : Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT) := by
  intro a b h
  apply 𝓕.inj
  have h2 : algebraMap 𝓕.A 𝓕.TT (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A a) = algebraMap 𝓕.A 𝓕.TT (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A b) := h
  have h3 := congrArg Subtype.val h2
  exact IsFractionRing.injective 𝓕.A (FractionRing 𝓕.A) h3

theorem cont_of_pts (hO : CoefficientRingProperties) (𝓕 : FamilyThroughAnchor 𝔊 φ0) [IsLocalRing 𝓕.TT] [Module.Finite (WeightDiamondIwasawaAlgebra D c) 𝓕.TT]
    (sepP : ∀ t : 𝓕.TT, (∀ x, IsApproximatedClassicalPoint 𝓕 x → x t = 0) → t = 0) (ζ : FamilyThroughAnchor.GaloisSubgroupOfK D →* 𝓕.TTˣ)
    (hpt : ∀ x, IsApproximatedClassicalPoint 𝓕 x → ∃ U : OpenSubgroup (FamilyThroughAnchor.GaloisSubgroupOfK D), ∀ g ∈ U, x (ζ g : 𝓕.TT) = 1) (k : ℕ) :
    ∃ U : OpenSubgroup (FamilyThroughAnchor.GaloisSubgroupOfK D), ∀ g ∈ U, (ζ g : 𝓕.TT) - 1 ∈ Ideal.span {a | 𝓕.IsInMaximalIdeal a} ^ k := by
  obtain ⟨⟨hdom, hdvr, hcomp, hres, -⟩, -⟩ := hO B c
  obtain ⟨hzp, -⟩ := ArtinGaloisProofs.f6_65.weightGroup_isFiniteZpModule_and_torsionFree D
  obtain ⟨hnoe, -, hpc⟩ := ArtinGaloisProofs.f6_65.coefficientRing_noetherian_normal_complete c
  have hfp : Fact B.p.Prime := B.fp
  have : IsNoetherianRing (WeightDiamondIwasawaAlgebra D c) := inferInstance
  have : IsLocalRing (WeightDiamondIwasawaAlgebra D c) := inferInstance
  have : IsAdicComplete (maximalIdeal (WeightDiamondIwasawaAlgebra D c)) (WeightDiamondIwasawaAlgebra D c) := inferInstance
  have hlh : IsLocalHom (ArtinSoluble.Iwasawa.aug c.O (WeightGroup D × Dg D)).toRingHom :=
    ⟨fun a h => (ArtinSoluble.Iwasawa.isUnit_iff a).2 h⟩
  have : Finite (ResidueField (WeightDiamondIwasawaAlgebra D c)) :=
    Finite.of_injective _ (ResidueField.map (ArtinSoluble.Iwasawa.aug c.O (WeightGroup D × Dg D)).toRingHom).injective
  have : IsAdicComplete (maximalIdeal (WeightDiamondIwasawaAlgebra D c)) 𝓕.TT := ArtinGaloisProofs.AdicCompleteApproximation.isAdicComplete_of_finite _ _
  let 𝒳 : Set (Ideal 𝓕.TT) := {I | ∃ x, IsApproximatedClassicalPoint 𝓕 x ∧ I = RingHom.ker x}
  have h𝒳 : ∀ t, (∀ I ∈ 𝒳, t ∈ I) → t = 0 := fun t ht =>
    sepP t fun x hx => (RingHom.mem_ker).mp (ht _ ⟨x, hx, rfl⟩)
  obtain ⟨F, hF𝒳, hFk⟩ := chevalley (R := WeightDiamondIwasawaAlgebra D c) (T := 𝓕.TT) 𝒳 h𝒳 k
  have key : ∀ F : Finset (Ideal 𝓕.TT), ↑F ⊆ 𝒳 →
      ∃ U : OpenSubgroup (FamilyThroughAnchor.GaloisSubgroupOfK D), ∀ g ∈ U, ∀ I ∈ F, (ζ g : 𝓕.TT) - 1 ∈ I := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact fun _ => ⟨⊤, fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩
    | insert I F _ ih =>
      intro hsub
      obtain ⟨U, hU⟩ := ih (fun J hJ => hsub (Finset.mem_insert_of_mem hJ))
      obtain ⟨x, hx, rfl⟩ := hsub (Finset.mem_insert_self I F)
      obtain ⟨V, hV⟩ := hpt x hx
      refine ⟨U ⊓ V, fun g hg J hJ => ?_⟩
      rcases Finset.mem_insert.mp hJ with rfl | hJ
      · rw [RingHom.mem_ker, map_sub, map_one, hV g (OpenSubgroup.mem_inf.mp hg).2, sub_self]
      · exact hU g (OpenSubgroup.mem_inf.mp hg).1 J hJ
  obtain ⟨U, hU⟩ := key F hF𝒳
  refine ⟨U, fun g hg => ?_⟩
  have h1 := hFk _ (hU g hg)
  have : FaithfulSMul (WeightDiamondIwasawaAlgebra D c) 𝓕.TT := (faithfulSMul_iff_algebraMap_injective _ _).mpr (alg_inj 𝓕)
  have : IsLocalHom (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT) := Algebra.IsIntegral.isLocalHom _ _
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow] at h1
  exact Ideal.pow_right_mono ((map_maximalIdeal_le _).trans (maximalIdeal_le_span_small 𝓕)) k h1

end
end ArtinGaloisProofs.F8_cen
