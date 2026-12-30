import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftSections.Lifts

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

section
variable {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field F] [Algebra A F] [Algebra L F] [Field AA] [Algebra F AA] {l : ℕ} {S : Set (HPlace k L)}

theorem isPairLift_keepW {io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S)}
    {si : A ≃ₐ[L] A} {h : towerGaloisGroup₂ k L A l S}
    {τ0 : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S)}
    (hτ0 : IsPairLift io si h τ0) (W : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S))
    (hPt : ∀ W' : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S), W'.1 = W.1.comap τ0.symm.toRingHom →
      ∃ j : towerGaloisGroup₂ A F AA l (ConstantAndGenericPlaces k L A F S), (∀ y, j (io y) = io y) ∧
        ∀ m, j m ∈ W.1 ↔ m ∈ W'.1) :
    ∃ τ, IsPairLift io si h τ ∧ ∀ m, τ m ∈ W.1 ↔ m ∈ W.1 := by
  let W' : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S) := ⟨W.1.comap τ0.symm.toRingHom, fun ht => W.2.1 (by
      ext x
      refine ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩
      have : τ0 x ∈ W.1.comap τ0.symm.toRingHom := by rw [ht]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at this
      simpa using this), fun c => by
      rw [ValuationSubring.mem_comap]
      change τ0.symm _ ∈ W.1
      rw [isPairLift_A hτ0]
      exact W.2.2 _⟩
  obtain ⟨j, hj, hjW⟩ := hPt W' rfl
  refine ⟨τ0.trans j.toRingEquiv, ⟨fun y => ?_, fun b => ?_⟩, fun m => ?_⟩
  · change j (τ0 (io y)) = _
    rw [hτ0.1, hj]
  · change j (τ0 _) = _
    rw [hτ0.2, AlgEquiv.commutes]
  · change j (τ0 m) ∈ W.1 ↔ _
    rw [hjW]
    change τ0.symm (τ0 m) ∈ W.1 ↔ _
    rw [RingEquiv.symm_apply_apply]

theorem isPairLift_uniqW (hF : IntermediateField.adjoin A (Set.range (algebraMap L F)) = ⊤)
    {io : twT k L A l S →+* twT A F AA l (ConstantAndGenericPlaces k L A F S)}
    (hio : ∀ a : L, io (algebraMap L _ a) = algebraMap F _ (algebraMap L F a))
    {W : towerPlace A F AA l (ConstantAndGenericPlaces k L A F S)} (hW : twStab W = ⊥)
    {si : A ≃ₐ[L] A} {h : towerGaloisGroup₂ k L A l S}
    {τ τ' : twT A F AA l (ConstantAndGenericPlaces k L A F S) ≃+* twT A F AA l (ConstantAndGenericPlaces k L A F S)}
    (hτ : IsPairLift io si h τ) (hτ' : IsPairLift io si h τ')
    (hW1 : ∀ m, τ m ∈ W.1 ↔ m ∈ W.1) (hW2 : ∀ m, τ' m ∈ W.1 ↔ m ∈ W.1) : ∀ x, τ' x = τ x := by
  obtain ⟨j, -, hjx⟩ := isPairLift_differ hF hio hτ hτ'
  have hj : j = 1 := eq_one_of_twStab_eq_bot hW (fun m => by
    have e : j m = τ' (τ.symm m) := by rw [hjx, RingEquiv.apply_symm_apply]
    rw [e, hW2, ← hW1, RingEquiv.apply_symm_apply])
  intro x
  rw [hjx, hj]; rfl

def GaloisConjContinuousAut {M : Type} [Field M] [Algebra F M] [Algebra.IsIntegral F M] (τ : M ≃+* M)
    (hk : KeepsBaseField (K := F) τ) : (M ≃ₐ[F] M) ≃ₜ* (M ≃ₐ[F] M) where
  toMulEquiv := GaloisConjMulEquiv τ hk
  continuous_toFun := galoisConjMulEquiv_cont τ hk
  continuous_invFun := galoisConjMulEquiv_cont τ.symm hk.symm

theorem galoisConjContinuousAut_apply {M : Type} [Field M] [Algebra F M] [Algebra.IsIntegral F M]
    (τ : M ≃+* M) (hk : KeepsBaseField (K := F) τ) (g : M ≃ₐ[F] M) (x : M) :
    GaloisConjContinuousAut τ hk g x = τ (g (τ.symm x)) := rfl

end

end G
end PadicSections

end
