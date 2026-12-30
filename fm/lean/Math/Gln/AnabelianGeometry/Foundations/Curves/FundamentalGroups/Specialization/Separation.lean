import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.GaussRingUniqueExtension
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.SeparationStatements
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.KummerTheory.RootsOfUnity

noncomputable section

open Polynomial Pointwise

namespace PadicSections
namespace K
namespace ClosedStabilizerSeparation

open S3SpecCut

theorem stab_closed {F M : Type} [Field F] [Field M] [Algebra F M] [IsGalois F M]
    (U : ValuationSubring M) : IsClosed ((S3Stab F M U : Subgroup (M ≃ₐ[F] M)) : Set (M ≃ₐ[F] M)) := by
  have e : ((S3Stab F M U : Subgroup (M ≃ₐ[F] M)) : Set (M ≃ₐ[F] M)) =
      ⋂ a : M, {σ : M ≃ₐ[F] M | σ a ∈ U ↔ a ∈ U} := by
    ext σ
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [e]
  apply isClosed_iInter
  intro a
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro σ hσ
  let K := IntermediateField.adjoin F ({a} : Set M)
  have : FiniteDimensional F K := IntermediateField.adjoin.finiteDimensional (IsGalois.integral F a)
  have hK : IsOpen (K.fixingSubgroup : Set (M ≃ₐ[F] M)) := K.fixingSubgroup_isOpen
  refine ⟨σ • (K.fixingSubgroup : Set (M ≃ₐ[F] M)), ?_, hK.leftCoset σ,
    ⟨1, K.fixingSubgroup.one_mem, by simp⟩⟩
  intro τ hτ
  rw [mem_leftCoset_iff] at hτ
  have hfix : (σ⁻¹ * τ) a = a :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ a (IntermediateField.mem_adjoin_simple_self F a)
  have hτa : τ a = σ a := by
    rw [AlgEquiv.mul_apply] at hfix
    have h2 := congrArg σ hfix
    rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h2
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hσ ⊢
  rwa [hτa]

theorem etSep_of (hKS : EveryCharacterIsKummerCharacter) (hPP : SeparationProPInputs.ClosedSubgroupLeKerCharacter) (hPow : SeparationProPInputs.RootScalingPowerCase) :
    GaussRingExtensionUnique.GaussExtensionRootSeparation := by
  intro p g L Om F E _ _ _ _ _ _ _ _ fL C O fO hL Vet hG U hU hmove
  obtain ⟨σ₀, hσ₀⟩ := hmove
  have hH := hL.1
  have hp := hH.prime
  have := hH.closed
  have := hH.char0
  have := S3Base.hypGalois hH
  have hGal : IsGalois F (S3M Om F E p) := S3Base.galois p
  let H : Subgroup (MaximalProPGaloisGroup Om F E p) := S3Stab F (S3M Om F E p) U
  have hcl : IsClosed (H : Set (MaximalProPGaloisGroup Om F E p)) := stab_closed U
  have hmemH : ∀ τ : MaximalProPGaloisGroup Om F E p, S3Push τ U = U → τ ∈ H := by
    intro τ hτ b
    have h1 : τ.symm (τ b) ∈ U ↔ τ b ∈ U := by
      change τ b ∈ S3Push τ U ↔ _
      rw [hτ]
    rw [AlgEquiv.symm_apply_apply] at h1
    exact h1.symm
  have hne : H ≠ ⊤ := by
    intro htop
    apply hσ₀
    have hinv : σ₀⁻¹ ∈ H := by rw [htop]; exact Subgroup.mem_top _
    ext x
    change σ₀.symm x ∈ U ↔ x ∈ U
    exact hinv x
  obtain ⟨φ, hopen, hHker, hφ1⟩ := hPP p g Om F E _ C hH H hcl hne
  obtain ⟨ζ, hζ⟩ := ConstantRootsOfUnity.prim Om p hp.pos
  have hK := hKS p g Om F E _ C hH 1 ζ
  rw [pow_one] at hK
  obtain ⟨h, D, w, hh0, hD, hw, hσw⟩ := hK hζ φ hopen
  have hw0 : w ≠ 0 := by
    intro e
    rw [e, zero_pow hp.ne_zero, eq_comm, map_eq_zero_iff _ (algebraMap F _).injective] at hw
    exact hh0 hw
  have hfixw : ∀ τ : MaximalProPGaloisGroup Om F E p, τ ∈ H → τ w = w := by
    intro τ hτ
    have h1 : φ τ = 1 := hHker hτ
    rw [hσw τ, h1]
    simp
  obtain ⟨σ, hσ⟩ : ∃ σ : MaximalProPGaloisGroup Om F E p, φ σ ≠ 1 := by
    by_contra hc
    push Not at hc
    exact hφ1 (MonoidHom.ext hc)
  have hmovew : σ w ≠ w := by
    intro e
    rw [hσw σ] at e
    have hk : (Multiplicative.toAdd (φ σ)).val ≠ 0 := by
      intro hk0
      apply hσ
      have : Multiplicative.toAdd (φ σ) = 0 := (ZMod.val_eq_zero _).1 hk0
      exact this
    have hlt : (Multiplicative.toAdd (φ σ)).val < p := by
      have : NeZero p := ⟨hp.ne_zero⟩
      exact ZMod.val_lt _
    have hz1 := hζ.pow_ne_one_of_pos_of_lt hk hlt
    apply hz1
    have e2 : (algebraMap F (S3M Om F E p) (algebraMap Om F (ζ ^ (Multiplicative.toAdd (φ σ)).val)) - 1) * w = 0 := by
      rw [sub_mul, one_mul, e, sub_self]
    rcases mul_eq_zero.1 e2 with e3 | e3
    · rw [sub_eq_zero] at e3
      have e4 : algebraMap F (S3M Om F E p) (algebraMap Om F (ζ ^ (Multiplicative.toAdd (φ σ)).val)) =
          algebraMap F (S3M Om F E p) (algebraMap Om F 1) := by rw [e3, map_one, map_one]
      exact (algebraMap Om F).injective ((algebraMap F _).injective e4)
    · exact absurd e3 hw0
  obtain ⟨c, hc⟩ := hPow p g L Om F E fL C O fO hL Vet hG h D w hh0 hD hw ⟨σ, hmovew⟩
  have hc0 : c ≠ 0 := by
    intro e
    have := hc 0 Vet.zero_mem
    rw [e, zero_pow hp.ne_zero, map_zero, zero_mul, zero_pow hp.ne_zero, sub_zero, map_zero] at this
    exact zero_ne_one this
  let cM : S3M Om F E p := algebraMap F (S3M Om F E p) (algebraMap Om F c)
  have hcM0 : cM ≠ 0 := by
    intro e
    apply hc0
    have e1 : algebraMap Om F c = 0 := (map_eq_zero_iff _ (algebraMap F (S3M Om F E p)).injective).1 e
    exact (map_eq_zero_iff _ (algebraMap Om F).injective).1 e1
  refine ⟨cM * w, algebraMap Om F (c ^ p) * h, ?_, hc, ?_, σ, ?_⟩
  · rw [mul_pow, hw, map_mul, map_pow, map_pow]
  · intro τ hτ
    rw [map_mul, AlgEquiv.commutes, hfixw τ (hmemH τ hτ)]
  · rw [map_mul, AlgEquiv.commutes]
    intro e
    exact hmovew (mul_left_cancel₀ hcM0 e)

end ClosedStabilizerSeparation
end K
end PadicSections

end
