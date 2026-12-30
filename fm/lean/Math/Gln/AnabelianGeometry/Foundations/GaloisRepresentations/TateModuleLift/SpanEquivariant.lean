import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.Intertwiners
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section L
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ]
  [Field F] [Algebra Ω F] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r}

theorem tateLiftLinearMap_comp_restriction_comm (hTM : ArtinSchreierPicard.TM) (X : ModelInDiscsAtInfinity M τ S.C) (T : PicardTorsionBasis l Ω F) (k₀ : FinitePadicSubfield l) (φ : Pic Ω F →+ Pic Ω F) (θ : ℂ_[l])
    (hA : ∀ o, ∀ v ∈ LiftableThetaPart T M φ θ, GaloisAndEndomorphismAction T k₀ τ φ o v ∈ LiftableThetaPart T M φ θ)
    (hK : ∀ σ y z, IsIsometryFixingField k σ → X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (Pic.push (τ σ) ∘ y) (S.V.g σ z)) (hk0 : ∀ σ, IsIsometryFixingField k σ → IsIsometryFixingField k₀ σ) :
    ∀ σ, IsIsometryFixingField k σ → TateLiftLinearMap X T (LiftableThetaPart T M φ θ) (mem_sameDiscClasses_of_liftableThetaPart T M φ θ) ∘ₗ StableSubspaceRestriction₂ _ _ hA (some σ) =
      S.V.g σ ∘ₗ TateLiftLinearMap X T (LiftableThetaPart T M φ θ) (mem_sameDiscClasses_of_liftableThetaPart T M φ θ) := by
  intro σ hσ
  apply LinearMap.ext
  intro v
  have h1 := hK σ _ _ hσ (tateLiftLinearMap_coverInclusionCondition X T (LiftableThetaPart T M φ θ) (mem_sameDiscClasses_of_liftableThetaPart T M φ θ) v)
  apply cover_point_ext_of_levels
  intro i
  obtain ⟨h, e⟩ := h1 i
  rw [LinearMap.comp_apply, LinearMap.comp_apply, e]
  show X.io ⟨T.b (((l : ℚ_[l]) ^ i)⁻¹ • (StableSubspaceRestriction₂ _ _ hA (some σ) v).1), _⟩ = _
  congr 1
  apply Subtype.ext
  show T.b (((l : ℚ_[l]) ^ i)⁻¹ • (if IsIsometryFixingField k₀ σ then mq T (Pic.push (τ σ)) else 0) v.1) =
    Pic.push (τ σ) (T.b (((l : ℚ_[l]) ^ i)⁻¹ • v.1))
  rw [if_pos (hk0 σ hσ), ← map_smul, ← map_torsion_basis_eq_matrix_apply hTM]

theorem stableSubspaceRestriction_bijective (hTM : ArtinSchreierPicard.TM) (T : PicardTorsionBasis l Ω F) (M : GaussModel b F) (k₀ : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (φ : Pic Ω F →+ Pic Ω F)
    (θ : ℂ_[l]) (hA : ∀ o, ∀ v ∈ LiftableThetaPart T M φ θ, GaloisAndEndomorphismAction T k₀ τ φ o v ∈ LiftableThetaPart T M φ θ) :
    ∀ σ, IsIsometryFixingField k₀ σ → Function.Bijective (StableSubspaceRestriction₂ _ _ hA (some σ)) := by
  intro σ hσ
  have hinj : Function.Injective (StableSubspaceRestriction₂ _ _ hA (some σ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply Subtype.ext
    have hv1 : mq T (Pic.push (τ σ)) v.1 = 0 := by
      have e : (StableSubspaceRestriction₂ _ _ hA (some σ) v).1 = (if IsIsometryFixingField k₀ σ then mq T (Pic.push (τ σ)) else 0) v.1 := rfl
      rw [if_pos hσ, hv] at e
      exact e.symm
    refine eq_zero_of_torsion_points_eq_zero T v.1 fun i => pic_push_injective_of_torsion_basis hTM T (τ σ) ?_
    rw [map_zero, map_torsion_basis_eq_matrix_apply hTM, map_smul, hv1, smul_zero, map_zero]
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem span_lattice_le_galoisIntertwiners {a : κ} {ε : ℤˣ} (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) {V : Type} [AddCommGroup V] [Module ℚ_[l] V]
    (ι : V →ₗ[ℚ_[l]] S.Z) (gV : Au l → Module.End ℚ_[l] V) (hio : ∀ σ, IsIsometryFixingField k σ → ι ∘ₗ gV σ = S.V.g σ ∘ₗ ι)
    (hLa : ∀ j ∈ InducedHomLattice X E, ∀ σ, IsIsometryFixingField k σ → j ∘ₗ S.V.g σ = E.V.g σ ∘ₗ j) :
    Submodule.span ℚ_[l] (MapSubgroupAlongEmbedding X E ι : Set (V →ₗ[ℚ_[l]] E.toSv.Z)) ≤ GaloisIntertwiners k gV E.V.g := by
  rw [Submodule.span_le]
  have hsub : MapSubgroupAlongEmbedding X E ι ≤ (GaloisIntertwiners k gV E.V.g).toAddSubgroup := by
    unfold MapSubgroupAlongEmbedding
    rw [AddSubgroup.closure_le]
    intro x hx
    obtain ⟨j', hj', rfl⟩ := hx
    change ∀ σ, IsIsometryFixingField k σ → (j' ∘ₗ ι) ∘ₗ gV σ = E.V.g σ ∘ₗ (j' ∘ₗ ι)
    intro σ hσ
    rw [LinearMap.comp_assoc, hio σ hσ, ← LinearMap.comp_assoc, hLa j' hj' σ hσ, LinearMap.comp_assoc]
  exact fun x hx => hsub hx
end L
end PadicSections.G.LocalCurveModels
