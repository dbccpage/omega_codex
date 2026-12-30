import Gln.ArtinConjecture.GaloisFields.Algebra.FixedPointDerivations.DerivationStep
set_option autoImplicit false
open scoped BigOperators
noncomputable section
namespace ArtinGaloisProofs.F8A_core
open ArtinGalois.FA

section ALoc
variable {B : Type} [CommRing B] (I : Ideal B) [I.IsPrime] {𝕂 : Type} [Field 𝕂] [Algebra (B ⧸ I) 𝕂]
  [FaithfulSMul (B ⧸ I) 𝕂] {𝒜 : Type} [CommRing 𝒜] [Algebra B 𝒜]

abbrev AlgebraLocalizedAtPrime (I : Ideal B) [I.IsPrime] (𝒜 : Type) [CommRing 𝒜] [Algebra B 𝒜] : Type :=
  Localization (Algebra.algebraMapSubmonoid 𝒜 I.primeCompl)

lemma yLift_unit (y : 𝒜 →+* 𝕂) (hy : ∀ x, y (algebraMap B 𝒜 x) = algebraMap (B ⧸ I) 𝕂 (Ideal.Quotient.mk I x))
    (m : Algebra.algebraMapSubmonoid 𝒜 I.primeCompl) : IsUnit (y m) := by
  obtain ⟨s, hs, hm⟩ := Submonoid.mem_map.mp m.2
  rw [← hm]
  show IsUnit (y (algebraMap B 𝒜 s))
  rw [hy]
  exact ι_unit I ⟨s, hs⟩

def yLift (y : 𝒜 →+* 𝕂) (hy : ∀ x, y (algebraMap B 𝒜 x) = algebraMap (B ⧸ I) 𝕂 (Ideal.Quotient.mk I x)) : AlgebraLocalizedAtPrime I 𝒜 →+* 𝕂 :=
  IsLocalization.lift (M := Algebra.algebraMapSubmonoid 𝒜 I.primeCompl) (yLift_unit I y hy)

lemma yLift_alg (y : 𝒜 →+* 𝕂) (hy : ∀ x, y (algebraMap B 𝒜 x) = algebraMap (B ⧸ I) 𝕂 (Ideal.Quotient.mk I x)) (a : 𝒜) :
    yLift I y hy (algebraMap 𝒜 (AlgebraLocalizedAtPrime I 𝒜) a) = y a :=
  IsLocalization.lift_eq (M := Algebra.algebraMapSubmonoid 𝒜 I.primeCompl) _ _

lemma alg_tower (b : B) : algebraMap (Localization.AtPrime I) (AlgebraLocalizedAtPrime I 𝒜) (algebraMap B _ b) =
    algebraMap 𝒜 (AlgebraLocalizedAtPrime I 𝒜) (algebraMap B 𝒜 b) := by
  rw [← IsScalarTower.algebraMap_apply B (Localization.AtPrime I) (AlgebraLocalizedAtPrime I 𝒜),
    IsScalarTower.algebraMap_apply B 𝒜 (AlgebraLocalizedAtPrime I 𝒜)]

lemma finite_over [Module.Free (Localization.AtPrime I) (AlgebraLocalizedAtPrime I 𝒜)] [Module.Finite (Localization.AtPrime I) (AlgebraLocalizedAtPrime I 𝒜)] :
    Set.Finite {y' : AlgebraLocalizedAtPrime I 𝒜 →+* 𝕂 | ∀ x, y' (algebraMap (Localization.AtPrime I) (AlgebraLocalizedAtPrime I 𝒜) x) = πI I x} := by
  letI : Algebra (Localization.AtPrime I) 𝕂 := (πI I).toAlgebra
  refine (Set.finite_range (fun φ : AlgebraLocalizedAtPrime I 𝒜 →ₐ[Localization.AtPrime I] 𝕂 => (φ : AlgebraLocalizedAtPrime I 𝒜 →+* 𝕂))).subset ?_
  intro y' hy'
  exact ⟨{ y' with commutes' := hy' }, rfl⟩

variable (γB : B ≃+* B) (hγI : ∀ x, γB x - x ∈ I) (γ : 𝒜 ≃+* 𝒜)
  (hγ : ∀ x, γ (algebraMap B 𝒜 x) = algebraMap B 𝒜 (γB x))
include hγI hγ

lemma map_sub𝒜 : (Algebra.algebraMapSubmonoid 𝒜 I.primeCompl).map γ.toMonoidHom =
    Algebra.algebraMapSubmonoid 𝒜 I.primeCompl := by
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := Submonoid.mem_map.mp hz
    obtain ⟨s, hs, rfl⟩ := Submonoid.mem_map.mp hw
    refine Submonoid.mem_map.mpr ⟨γB s, ?_, (hγ s).symm⟩
    rw [Ideal.mem_primeCompl_iff] at hs ⊢
    exact fun h => hs ((γB_mem_iff I γB hγI s).mp h)
  · intro hz
    obtain ⟨s, hs, rfl⟩ := Submonoid.mem_map.mp hz
    refine Submonoid.mem_map.mpr ⟨algebraMap B 𝒜 (γB.symm s), Submonoid.mem_map.mpr ⟨γB.symm s, ?_, rfl⟩, ?_⟩
    · rw [Ideal.mem_primeCompl_iff] at hs ⊢
      intro h
      exact hs (by simpa using (γB_mem_iff I γB hγI (γB.symm s)).mpr h)
    · show γ (algebraMap B 𝒜 (γB.symm s)) = algebraMap B 𝒜 s
      rw [hγ, RingEquiv.apply_symm_apply]

def γI : AlgebraLocalizedAtPrime I 𝒜 ≃+* AlgebraLocalizedAtPrime I 𝒜 :=
  IsLocalization.ringEquivOfRingEquiv (M := Algebra.algebraMapSubmonoid 𝒜 I.primeCompl)
    (T := Algebra.algebraMapSubmonoid 𝒜 I.primeCompl) _ _ γ (map_sub𝒜 I γB hγI γ hγ)

lemma γI_alg (x : 𝒜) : γI I γB hγI γ hγ (algebraMap 𝒜 (AlgebraLocalizedAtPrime I 𝒜) x) = algebraMap 𝒜 (AlgebraLocalizedAtPrime I 𝒜) (γ x) :=
  IsLocalization.ringEquivOfRingEquiv_eq _ x

lemma localizedAut_algebraMap (x : Localization.AtPrime I) :
    γI I γB hγI γ hγ (algebraMap (Localization.AtPrime I) (AlgebraLocalizedAtPrime I 𝒜) x) =
      algebraMap (Localization.AtPrime I) (AlgebraLocalizedAtPrime I 𝒜) (σI I γB hγI x) := by
  have : (γI I γB hγI γ hγ : AlgebraLocalizedAtPrime I 𝒜 →+* AlgebraLocalizedAtPrime I 𝒜).comp (algebraMap (Localization.AtPrime I) (AlgebraLocalizedAtPrime I 𝒜)) =
      (algebraMap (Localization.AtPrime I) (AlgebraLocalizedAtPrime I 𝒜)).comp (σI I γB hγI : Localization.AtPrime I →+* _) := by
    refine IsLocalization.ringHom_ext I.primeCompl ?_
    ext b
    simp only [RingHom.comp_apply, RingHom.coe_coe, σI_alg, alg_tower, γI_alg, hγ]
  exact congrArg (fun F : Localization.AtPrime I →+* AlgebraLocalizedAtPrime I 𝒜 => F x) this

theorem bij :
    Set.BijOn (fun y' : AlgebraLocalizedAtPrime I 𝒜 →+* 𝕂 => y'.comp (algebraMap 𝒜 (AlgebraLocalizedAtPrime I 𝒜)))
      {y' | (∀ x, y' (algebraMap (Localization.AtPrime I) (AlgebraLocalizedAtPrime I 𝒜) x) = πI I x) ∧
        ∀ x, y' (γI I γB hγI γ hγ x) = y' x}
      {y | (∀ x, y (algebraMap B 𝒜 x) = algebraMap (B ⧸ I) 𝕂 (Ideal.Quotient.mk I x)) ∧ ∀ x, y (γ x) = y x} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro y' ⟨h1, h2⟩
    refine ⟨fun x => ?_, fun x => ?_⟩
    · simp only [RingHom.comp_apply]
      rw [← alg_tower, h1, πI_alg]
      rfl
    · simp only [RingHom.comp_apply]
      rw [← γI_alg I γB hγI γ hγ, h2]
  · intro y₁ _ y₂ _ h
    exact IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid 𝒜 I.primeCompl) h
  · rintro y ⟨h1, h2⟩
    refine ⟨yLift I y h1, ⟨fun x => ?_, fun x => ?_⟩, ?_⟩
    · have : (yLift I y h1).comp (algebraMap (Localization.AtPrime I) (AlgebraLocalizedAtPrime I 𝒜)) = πI I := by
        refine IsLocalization.ringHom_ext I.primeCompl ?_
        ext b
        simp only [RingHom.comp_apply, alg_tower, yLift_alg, πI_alg, h1]
        rfl
      exact congrArg (fun F : Localization.AtPrime I →+* 𝕂 => F x) this
    · have : (yLift I y h1).comp (γI I γB hγI γ hγ : AlgebraLocalizedAtPrime I 𝒜 →+* AlgebraLocalizedAtPrime I 𝒜) = yLift I y h1 := by
        refine IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid 𝒜 I.primeCompl) ?_
        ext a
        simp only [RingHom.comp_apply, RingHom.coe_coe, γI_alg, yLift_alg, h2]
      exact congrArg (fun F : AlgebraLocalizedAtPrime I 𝒜 →+* 𝕂 => F x) this
    · exact IsLocalization.lift_comp _

end ALoc

end ArtinGaloisProofs.F8A_core
