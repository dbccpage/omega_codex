import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.ProfiniteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ} {S : Set (HPlace k L)}

def ActsByConjModulo (io : twT k L A l S →+* ExtendedTower k L A F AA l S)
    (U : Subgroup (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S))) (si : A ≃ₐ[L] A) : Prop :=
  ∃ τ : RingAut (ExtendedTower k L A F AA l S), IsTowerLift io si τ ∧ ∃ j ∈ EmbeddingFixingSubgroup io,
    ∀ g g', twIsConj τ g g' → g' * (j * g * j⁻¹)⁻¹ ∈ U

section
variable (hgen : IntermediateField.adjoin A (Set.range (algebraMap L F)) = ⊤)
  (io : twT k L A l S →+* ExtendedTower k L A F AA l S)
  (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
  (U : Subgroup (towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S)))
include hgen hio

theorem actsByConjModulo_all [hUn : U.Normal] {si : A ≃ₐ[L] A} (h : ActsByConjModulo io U si)
    (τ : RingAut (ExtendedTower k L A F AA l S)) (hτ : IsTowerLift io si τ) :
    ∃ j ∈ EmbeddingFixingSubgroup io, ∀ g g', twIsConj τ g g' → g' * (j * g * j⁻¹)⁻¹ ∈ U := by
  obtain ⟨τ1, hτ1, j, hj, hjU⟩ := h
  obtain ⟨j0, hj0, hx⟩ := isTowerLift_eq_comp_of_isTowerLift hgen io hio hτ1 hτ
  have hk1 := keepsBaseField_of_isTowerLift hgen io hio si τ1 hτ1
  refine ⟨j0 * j, (EmbeddingFixingSubgroup io).mul_mem hj0 hj, fun g g' hgg => ?_⟩
  let g1 := GaloisConjMulEquiv τ1 hk1 g
  have h1 : twIsConj τ1 g g1 := fun x => rfl
  have hg' : g' = j0 * g1 * j0⁻¹ := by
    refine AlgEquiv.ext fun x => ?_
    rw [hgg x]
    change τ (g (τ.symm x)) = j0 (τ1 (g (τ1.symm (j0.symm x))))
    have e : τ.symm x = τ1.symm (j0.symm x) := by
      rw [RingEquiv.symm_apply_eq, hx, RingEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    rw [e, hx]
  have hu := hjU g g1 h1
  have : g' * (j0 * j * g * (j0 * j)⁻¹)⁻¹ = j0 * (g1 * (j * g * j⁻¹)⁻¹) * j0⁻¹ := by
    rw [hg']; group
  rw [this]
  exact hUn.conj_mem _ hu j0

theorem actsByConjModulo_one : ActsByConjModulo io U 1 := by
  refine ⟨1, isLift_one io, 1, (EmbeddingFixingSubgroup io).one_mem, fun g g' hgg => ?_⟩
  have : g' = g := AlgEquiv.ext fun x => hgg x
  rw [this]; simp [U.one_mem]

theorem actsByConjModulo_mul [hUn : U.Normal]
    (hUs : ∀ σ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃* towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S),
      Continuous σ → ∀ g ∈ U, σ g ∈ U)
    {si1 si2 : A ≃ₐ[L] A} (h1 : ActsByConjModulo io U si1) (h2 : ActsByConjModulo io U si2) :
    ActsByConjModulo io U (si1 * si2) := by
  have := isIntegral_extendedTower k L A F AA l S
  obtain ⟨τ1, hτ1, j1, hj1, hU1⟩ := h1
  obtain ⟨τ2, hτ2, j2, hj2, hU2⟩ := h2
  have hk1 := keepsBaseField_of_isTowerLift hgen io hio si1 τ1 hτ1
  have hk2 := keepsBaseField_of_isTowerLift hgen io hio si2 τ2 hτ2
  let c1 := GaloisConjMulEquiv τ1 hk1
  have hc1 : Continuous c1 := galoisConjMulEquiv_cont τ1 hk1
  have hj' : c1 j2 * j1 ∈ EmbeddingFixingSubgroup io :=
    (EmbeddingFixingSubgroup io).mul_mem (fun y => isTowerLift_conj_fixes_range io hτ1 j2 hj2 y) hj1
  refine ⟨τ1 * τ2, isTowerLift_mul io hτ2 hτ1, c1 j2 * j1, hj', fun g g' hgg => ?_⟩
  let g2 := GaloisConjMulEquiv τ2 hk2 g
  have hu2 := hU2 g g2 (fun x => rfl)
  have hu1 := hU1 g (c1 g) (fun x => rfl)
  have eg' : g' = c1 g2 := AlgEquiv.ext fun x => by rw [hgg x]; rfl
  have e2 : g2 = (g2 * (j2 * g * j2⁻¹)⁻¹) * (j2 * g * j2⁻¹) := by group
  have key : c1 g2 = c1 (g2 * (j2 * g * j2⁻¹)⁻¹) * (c1 j2 * c1 g * (c1 j2)⁻¹) := by
    conv_lhs => rw [e2]
    simp only [map_mul, map_inv]
  have : g' * (c1 j2 * j1 * g * (c1 j2 * j1)⁻¹)⁻¹ =
      c1 (g2 * (j2 * g * j2⁻¹)⁻¹) * (c1 j2 * (c1 g * (j1 * g * j1⁻¹)⁻¹) * (c1 j2)⁻¹) := by
    rw [eg', key]; group
  rw [this]
  exact U.mul_mem (hUs c1 hc1 _ hu2) (hUn.conj_mem _ hu1 _)

theorem actsByConjModulo_inv [hUn : U.Normal] {si : A ≃ₐ[L] A} (h : ActsByConjModulo io U si) :
    ActsByConjModulo io U si⁻¹ := by
  obtain ⟨τ, hτ, j, hj, hU⟩ := h
  refine ⟨τ⁻¹, isTowerLift_inv io hτ, j⁻¹, (EmbeddingFixingSubgroup io).inv_mem hj, fun g g' hgg => ?_⟩
  have hc : twIsConj τ g' g := fun x => by
    have := hgg (τ.symm x)
    change g' (τ.symm x) = τ.symm (g (τ (τ.symm x))) at this
    rw [RingEquiv.apply_symm_apply] at this
    rw [this, RingEquiv.apply_symm_apply]
  have hw := hU g' g hc
  have : g' * (j⁻¹ * g * j⁻¹⁻¹)⁻¹ = j⁻¹ * (g * (j * g' * j⁻¹)⁻¹)⁻¹ * j⁻¹⁻¹ := by group
  rw [this]
  exact hUn.conj_mem _ (U.inv_mem hw) _

theorem actsByConjModulo_conj [hUn : U.Normal]
    (hUs : ∀ σ : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S) ≃* towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S),
      Continuous σ → ∀ g ∈ U, σ g ∈ U)
    {si si0 : A ≃ₐ[L] A} (h : ActsByConjModulo io U si) (τ0 : RingAut (ExtendedTower k L A F AA l S))
    (hτ0 : IsTowerLift io si0 τ0) : ActsByConjModulo io U (si0 * si * si0⁻¹) := by
  have := isIntegral_extendedTower k L A F AA l S
  obtain ⟨τ, hτ, j, hj, hU⟩ := h
  have hk0 := keepsBaseField_of_isTowerLift hgen io hio si0 τ0 hτ0
  have hk0' := keepsBaseField_of_isTowerLift hgen io hio si0⁻¹ τ0⁻¹ (isTowerLift_inv io hτ0)
  have hk := keepsBaseField_of_isTowerLift hgen io hio si τ hτ
  let c0 := GaloisConjMulEquiv τ0 hk0
  have hc0 : Continuous c0 := galoisConjMulEquiv_cont τ0 hk0
  refine ⟨τ0 * τ * τ0⁻¹, isTowerLift_mul io (isTowerLift_inv io hτ0) (isTowerLift_mul io hτ hτ0),
    c0 j, fun y => isTowerLift_conj_fixes_range io hτ0 j hj y, fun g g' hgg => ?_⟩
  let gh := GaloisConjMulEquiv (τ0⁻¹ : RingAut _) hk0' g
  have hu := hU gh (GaloisConjMulEquiv τ hk gh) (fun x => rfl)
  have eg' : g' = c0 (GaloisConjMulEquiv τ hk gh) := AlgEquiv.ext fun x => by rw [hgg x]; rfl
  have eg : c0 gh = g := AlgEquiv.ext fun x => by
    change τ0 (τ0.symm (g (τ0.symm.symm (τ0.symm x)))) = g x
    simp
  have : g' * (c0 j * g * (c0 j)⁻¹)⁻¹ = c0 (GaloisConjMulEquiv τ hk gh * (j * gh * j⁻¹)⁻¹) := by
    rw [eg', ← eg]; simp only [map_mul, map_inv]
  rw [this]
  exact hUs c0 hc0 _ hu

end

end G
end PadicSections
