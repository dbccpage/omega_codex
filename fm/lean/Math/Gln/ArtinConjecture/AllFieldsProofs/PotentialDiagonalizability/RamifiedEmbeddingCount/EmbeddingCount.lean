import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfWithCoefficients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RamifiedEmbeddingCount
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
variable {p : ℕ} [Fact p.Prime]

theorem count_over {F K' E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] K'] (hK : F ≤ K')
    (hsplit : Splits K' E') (σ : F →ₐ[ℚ_[p]] E') (N : ℕ)
    (hN : Module.finrank ℚ_[p] K' = N * Module.finrank ℚ_[p] F) :
    Nat.card {σ' : SgK K' E' // σ'.comp (IntermediateField.inclusion hK) = σ} = N := by
  let _ : Algebra F K' := (IntermediateField.inclusion hK).toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] F K' :=
    IsScalarTower.of_algebraMap_eq fun x => ((IntermediateField.inclusion hK).commutes x).symm
  have : FiniteDimensional F K' := Module.Finite.of_restrictScalars_finite ℚ_[p] F K'
  have hr : Module.finrank F K' = N := by
    have h := Module.finrank_mul_finrank ℚ_[p] F K'
    rw [hN, mul_comm N] at h
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos h
  rw [← hr, ← PadicHodge.O.fib_card (F := ℚ_[p]) (B := F) (C := K') (K := Qp p) (E'.val.comp σ)]
  refine Nat.card_congr
    { toFun := fun σ' => ⟨E'.val.comp σ'.1, fun b => ?_⟩
      invFun := fun τ => ⟨τ.1.codRestrict E'.toSubalgebra (fun x => hsplit τ.1 x), ?_⟩
      left_inv := fun σ' => ?_
      right_inv := fun τ => ?_ }
  · have h := congrArg (fun g : F →ₐ[ℚ_[p]] E' => ((g b : E') : Qp p)) σ'.2
    exact h
  · apply AlgHom.ext
    intro b
    apply Subtype.ext
    exact τ.2 b
  · rfl
  · rfl

theorem agree_U {𝒦 U K' E' : PadicCoeffField p} (hKU : 𝒦 ≤ U) (hUK : U ≤ K')
    (hgen : U = 𝒦 ⊔ IntermediateField.adjoin ℚ_[p] {ζ : Qp p | ζ ∈ K' ∧ ∃ k : ℕ, 0 < k ∧ ¬ p ∣ k ∧ ζ ^ k = 1})
    (σ₁ σ₂ : SgK K' E') :
    (σ₁.comp (IntermediateField.inclusion (hKU.trans hUK)) = σ₂.comp (IntermediateField.inclusion (hKU.trans hUK)) ∧
      ∀ ζ : K', (∃ k : ℕ, 0 < k ∧ ¬ p ∣ k ∧ ζ ^ k = 1) → σ₁ ζ = σ₂ ζ) ↔
    σ₁.comp (IntermediateField.inclusion hUK) = σ₂.comp (IntermediateField.inclusion hUK) := by
  constructor
  · rintro ⟨h1, h2⟩
    let A : Subalgebra ℚ_[p] (Qp p) := (AlgHom.equalizer σ₁ σ₂).map K'.val
    have hinv : ∀ x ∈ A, x⁻¹ ∈ A := by
      rintro x ⟨y, hy, rfl⟩
      refine ⟨y⁻¹, ?_, ?_⟩
      · have hy' : σ₁ y = σ₂ y := hy
        show σ₁ y⁻¹ = σ₂ y⁻¹
        rw [map_inv₀, map_inv₀, hy']
      · simp
    let T : IntermediateField ℚ_[p] (Qp p) := A.toIntermediateField hinv
    have hmem : ∀ x : K', σ₁ x = σ₂ x → (x : Qp p) ∈ T := fun x hx => ⟨x, hx, rfl⟩
    have hUT : U ≤ T := by
      rw [hgen]
      refine sup_le ?_ ?_
      · intro b hb
        have h := congrArg (fun g : 𝒦 →ₐ[ℚ_[p]] E' => g ⟨b, hb⟩) h1
        exact hmem ⟨b, hKU.trans hUK hb⟩ h
      · rw [IntermediateField.adjoin_le_iff]
        rintro ζ ⟨hζ, hroot⟩
        obtain ⟨k, hk0, hkp, hk⟩ := hroot
        refine hmem ⟨ζ, hζ⟩ (h2 ⟨ζ, hζ⟩ ⟨k, hk0, hkp, ?_⟩)
        apply Subtype.ext
        simpa using hk
    apply AlgHom.ext
    intro u
    obtain ⟨y, hy, hyu⟩ := hUT u.2
    have e : IntermediateField.inclusion hUK u = y := Subtype.ext hyu.symm
    simp only [AlgHom.comp_apply]
    rw [e]
    exact hy
  · intro h
    refine ⟨?_, fun ζ hroot => ?_⟩
    · apply AlgHom.ext
      intro b
      have h' := congrArg (fun g : U →ₐ[ℚ_[p]] E' => g ⟨b, hKU b.2⟩) h
      exact h'
    · have hζU : (ζ : Qp p) ∈ U := by
        rw [hgen]
        exact (le_sup_right : IntermediateField.adjoin ℚ_[p] _ ≤ 𝒦 ⊔ _)
          (IntermediateField.subset_adjoin ℚ_[p] _ ⟨ζ.2, by
            obtain ⟨k, hk0, hkp, hk⟩ := hroot
            refine ⟨k, hk0, hkp, ?_⟩
            have := congrArg (fun x : K' => (x : Qp p)) hk
            simpa using this⟩)
      have h' := congrArg (fun g : U →ₐ[ℚ_[p]] E' => g ⟨ζ, hζU⟩) h
      exact h'

end ArtinAllFieldsProofs.RamifiedEmbeddingCount
