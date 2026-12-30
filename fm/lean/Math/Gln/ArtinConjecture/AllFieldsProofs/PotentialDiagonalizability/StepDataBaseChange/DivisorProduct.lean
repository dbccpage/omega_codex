import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EmbeddingComponentSubfield
open PadicHodge PadicHodge.O ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem exists_prod_mul_quotient_of_vanishing {ι T C : Type} [CommRing T] [CommRing C] [IsDomain C] (P : T → Prop) (ξ : ι → T)
    (f : ι → T →+* C) (h1 : ∀ i r, P r → f i r = 0 → ∃ s, P s ∧ r = ξ i * s)
    (h2 : ∀ i j, f i (ξ j) = 0 → i = j) (s : Finset ι) (r : T) (hr : P r)
    (h : ∀ i ∈ s, f i r = 0) : ∃ q, P q ∧ r = (∏ i ∈ s, ξ i) * q := by
  induction s using Finset.induction_on with
  | empty => exact ⟨r, hr, by simp⟩
  | insert i s hi ih =>
    obtain ⟨q, hq, rfl⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have e := h i (Finset.mem_insert_self _ _)
    rw [map_mul, map_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at e
    rcases e with ⟨j, hj, e⟩ | e
    · exact absurd (h2 _ _ e ▸ hj) hi
    · obtain ⟨q', hq', rfl⟩ := h1 i q hq e
      exact ⟨q', hq', by rw [Finset.prod_insert hi]; ring⟩

theorem theta_coeffInclusion_eq_theta_comp {E E₁ : PadicCoeffField p} (h : E ≤ E₁) (σ : Sg E₁) (r : IntegersTensorAinf E) :
    thS σ (tensorAinfInclusion h r) = thS (σ.comp (IntermediateField.inclusion h)) r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    rw [tensorAinfInclusion, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, (isTheta_thetaEmbedding σ) _ x, (isTheta_thetaEmbedding _) a x]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem lies_inc {K K₁ E E₁ : PadicCoeffField p} (hEE : E ≤ E₁) (hK : K ≤ K₁) (τ : SgK K E) (τ₁ : SgK K₁ E₁)
    (hemb : τ₁.comp (IntermediateField.inclusion hK) = (IntermediateField.inclusion hEE).comp τ)
    (σ : Sg E₁) (h : Lies σ τ₁) : Lies (σ.comp (IntermediateField.inclusion hEE)) τ := by
  intro z
  have h1 := congrArg (fun f => f z) hemb
  simp only [AlgHom.comp_apply] at h1
  change σ (IntermediateField.inclusion hEE (τ z)) = (z : Qp p)
  rw [← h1]
  exact h _

theorem unit_of_assoc {R : Type} [CommRing R] [IsDomain R] {A Q D : R} (h1 : Associated (A * Q) D)
    (h2 : Associated A D) (hA : A ≠ 0) : IsUnit Q := by
  obtain ⟨u, hu⟩ := h2
  obtain ⟨v, hv⟩ := h1
  have e : A * (Q * v) = A * u := by rw [← mul_assoc, hv, hu]
  have hQ := mul_left_cancel₀ hA e
  exact isUnit_of_mul_isUnit_left (hQ ▸ u.isUnit)

end ArtinAllFieldsProofs.EmbeddingComponentSubfield
