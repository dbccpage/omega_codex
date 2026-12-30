import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.SubdivisionDefs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.StepDataBaseChange.BreuilKisinInclusion
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.StepDataBaseChange.ComponentMap
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.StepDataBaseChange.RootsOfUnity
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.StepDataBaseChange.DivisorProduct
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.StepDataBaseChange.Separation
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.StepDataBaseChange.EmbeddingsSameComponent
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem stepKSub {B B₁ : Base p} {E E₁ : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] E₁]
    (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) (ϖ₁ : OE E₁) (hE₁ : IsSplittingCoefficientField B₁ E₁ ϖ₁) (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x)
    (hEE : E ≤ E₁) (hK : B.𝒦 ≤ B₁.𝒦) (hM : B₁.M = B.M) (e : ℕ) (he : 0 < e) (hx : B₁.x ^ e = B.x) {d : ℕ}
    (b : SgK B.𝒦 E × Fin d ≃ SgK B₁.𝒦 E₁)
    (hemb : ∀ τ c, (b (τ, c)).comp (IntermediateField.inclusion hK) = (IntermediateField.inclusion hEE).comp τ) :
    ∃ X₁ : DistinguishedElementData B₁.𝒦 E₁, SplittingBaseChangeData X X₁ hEE hK b ∧ ∀ τ₁ τ₁' : SgK B₁.𝒦 E₁, X₁.j τ₁ = X₁.j τ₁' ↔
      ∀ ζ : B₁.𝒦, (∃ k : ℕ, 0 < k ∧ ¬ p ∣ k ∧ ζ ^ k = 1) → τ₁ ζ = τ₁' ζ := by
  obtain ⟨X₁, hX₁, hsep, hlies⟩ : ∃ X₁ : DistinguishedElementData B₁.𝒦 E₁, X₁.u = B₁.x ∧
      (∀ i j, PadicHodge.O.thS (ArtinAllFieldsProofs.SpecialFibreStepConstruction.σOf i) (X₁.ξ j) = 0 → i = j) ∧
      ∀ i : SgK B₁.𝒦 E₁, Lies (ArtinAllFieldsProofs.SpecialFibreStepConstruction.σOf i) i :=
    ⟨ArtinAllFieldsProofs.EmbeddingComponentSubfield.mkK B₁ ϖ₁ hE₁, rfl, fun _ _ h => ArtinAllFieldsProofs.EmbeddingComponentSubfield.eq_of_theta_stepData_xi_eq_zero B₁ ϖ₁ hE₁ h,
      ArtinAllFieldsProofs.EmbeddingComponentSubfield.chosenEmbedding_lies_over B₁⟩
  have hle : B₁.𝒦 ≤ E₁ := fun z hz => by
    simpa using hE₁.split (IntermediateField.val B₁.𝒦) ⟨z, hz⟩
  have hj : ∀ τ c, (X₁.j (b (τ, c))).comp (inc hEE) = X.j τ := by
    intro τ c
    obtain ⟨σ₁, hσ₁⟩ := ArtinAllFieldsProofs.EmbeddingComponentSubfield.lies_ex (b (τ, c))
    rw [ArtinAllFieldsProofs.EmbeddingComponentSubfield.j_eq_K X₁ σ₁ _ hσ₁, O.jS_comp_inc,
      ArtinAllFieldsProofs.EmbeddingComponentSubfield.j_eq_K X (σ₁.comp (IntermediateField.inclusion hEE)) τ ?_]
    exact ArtinAllFieldsProofs.EmbeddingComponentSubfield.lies_inc hEE hK τ _ (hemb τ c) σ₁ hσ₁
  refine ⟨X₁, ⟨hM, hX₁, hemb, hj, ?_, ?_, ?_⟩, ?_⟩
  · intro ψ
    obtain ⟨τ, rfl⟩ := ArtinAllFieldsProofs.EmbeddingComponentSubfield.j_surj_K X ψ
    exact ⟨X₁.j (b (τ, (b.symm (IntermediateField.inclusion hle)).2)), hj _ _⟩
  · intro y hy
    obtain ⟨r, hr, hred⟩ := X.liftS (fun _ => y) (fun _ => hy)
    let ψ₁ : SpecialFibreComponents E₁ := X₁.j (IntermediateField.inclusion hle)
    rw [hX] at hr
    have hr₁ : tensorAinfInclusion hEE r ∈ BreuilKisinCoeffSubmodule B₁.𝒦 E₁ X₁.u := by
      rw [hX₁]; exact ArtinAllFieldsProofs.EmbeddingComponentSubfield.breuilKisinCoeffSubmodule_incT hK e he hx hEE r hr
    have h1 := X₁.redS ψ₁ _ hr₁
    have h2 := hred (ψ₁.comp (inc hEE))
    rw [ArtinAllFieldsProofs.EmbeddingComponentSubfield.reduction_coeffInclusion_eq_reduction_comp] at h1
    rwa [h2] at h1
  · have hdiv : ∀ τ, ∃ q, q ∈ BreuilKisinCoeffSubmodule B₁.𝒦 E₁ X₁.u ∧
        tensorAinfInclusion hEE (X.ξ τ) = (∏ c, X₁.ξ (b (τ, c))) * q := by
      intro τ
      have h0 := X.ξS τ
      rw [hX] at h0
      have hr : tensorAinfInclusion hEE (X.ξ τ) ∈ BreuilKisinCoeffSubmodule B₁.𝒦 E₁ X₁.u := by
        rw [hX₁]; exact ArtinAllFieldsProofs.EmbeddingComponentSubfield.breuilKisinCoeffSubmodule_incT hK e he hx hEE _ h0
      exact ArtinAllFieldsProofs.EmbeddingComponentSubfield.exists_prod_mul_quotient_of_vanishing (· ∈ BreuilKisinCoeffSubmodule B₁.𝒦 E₁ X₁.u) (fun c => X₁.ξ (b (τ, c)))
        (fun c => PadicHodge.O.thS (ArtinAllFieldsProofs.SpecialFibreStepConstruction.σOf (b (τ, c))))
        (fun c r hr0 h0 => (X₁.ker _ _ _ (hlies _) (PadicHodge.O.isTheta_thetaEmbedding _)).2 r hr0 h0)
        (fun c c' h0 => congrArg Prod.snd (b.injective (hsep _ _ h0)))
        Finset.univ _ hr (fun c _ => by
          rw [ArtinAllFieldsProofs.EmbeddingComponentSubfield.theta_coeffInclusion_eq_theta_comp]
          exact (X.ker _ τ _ (ArtinAllFieldsProofs.EmbeddingComponentSubfield.lies_inc hEE hK τ _ (hemb τ c) _ (hlies _))
            (PadicHodge.O.isTheta_thetaEmbedding _)).1)
    choose q hqS hq using hdiv
    have e2 : ∏ τ, ∏ c, X₁.ξ (b (τ, c)) = ∏ τ₁, X₁.ξ τ₁ :=
      (Fintype.prod_prod_type (fun x => X₁.ξ (b x))).symm.trans (Equiv.prod_comp b X₁.ξ)
    have e1 : tensorAinfInclusion hEE (∏ τ, X.ξ τ) = (∏ τ₁, X₁.ξ τ₁) * ∏ τ, q τ := by
      rw [map_prod, ← e2, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun τ _ => hq τ
    have exi : tensorAinfInclusion hEE ((1 : OE E) ⊗ₜ[ℤ_[p]] xi p) = (1 : OE E₁) ⊗ₜ[ℤ_[p]] xi p := by
      rw [tensorAinfInclusion, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
    have hu : ∀ τ ψ, IsUnit (red ψ (q τ)) := by
      intro τ ψ
      have hA0 : red ψ (∏ τ₁, X₁.ξ τ₁) ≠ 0 := by
        rw [map_prod]
        refine Finset.prod_ne_zero_iff.2 fun τ₁ _ => ?_
        by_cases hψ : ψ = X₁.j τ₁
        · subst hψ
          intro h0
          exact X₁.u0 ((X₁.act τ₁).eq_zero_iff.1 h0)
        · exact (X₁.inact τ₁ ψ hψ).ne_zero
      have h1 := (X.prod.map (tensorAinfInclusion hEE)).map (red ψ)
      rw [e1, exi, map_mul] at h1
      have h2 := X₁.prod.map (red ψ)
      have hQ := ArtinAllFieldsProofs.EmbeddingComponentSubfield.unit_of_assoc h1 h2 hA0
      rw [map_prod] at hQ
      exact IsUnit.prod_iff.1 hQ τ (Finset.mem_univ _)
    intro τ
    obtain ⟨r', hr'S, hr'⟩ := X₁.unitS (q τ) (hqS τ) (hu τ)
    refine ⟨⟨q τ, r', hr', by rw [mul_comm]; exact hr'⟩, ?_, ?_, ?_⟩
    · rw [← hX₁]; exact hqS τ
    · rw [← hX₁]; exact hr'S
    · rw [hq τ]; exact mul_comm _ _
  · intro τ₁ τ₁'
    exact ⟨fun hjj ζ ⟨k, hk, hpk, hζ⟩ => ArtinAllFieldsProofs.EmbeddingComponentSubfield.apply_rootOfUnity_eq_of_component_eq X₁ τ₁ τ₁' hjj ζ k hk hpk hζ,
      fun h => ArtinAllFieldsProofs.EmbeddingComponentSubfield.j_back B₁ ϖ₁ hE₁ X₁ τ₁ τ₁' h⟩
end ArtinAllFieldsProofs.PotentialDiagonalisability
