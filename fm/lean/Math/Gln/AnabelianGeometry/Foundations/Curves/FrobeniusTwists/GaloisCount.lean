import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwists.PlacesInExtension
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwists.Iteration

namespace PadicSections
namespace G
namespace TwistedFixedPlaceCount

open B WeilBoundSetting FixedPlaceAsymptotics PlacesOverFiniteExtension

variable {k K0 M : Type} [Field k] [Field K0] [Field M] [Algebra k K0] [Algebra K0 M]
  [Algebra k M] [IsScalarTower k K0 M] [FiniteDimensional K0 M]

theorem push_mul (a b : M ≃ₐ[K0] M) (V : HPlace k M) :
    HPlace.push (ofAlg (k := k) (a * b)) V =
      HPlace.push (ofAlg (k := k) a) (HPlace.push (ofAlg (k := k) b) V) := by
  apply Subtype.ext; ext x
  rw [push_mem, push_mem, push_mem]
  rfl

theorem push_one (V : HPlace k M) : HPlace.push (ofAlg (k := k) (1 : M ≃ₐ[K0] M)) V = V := by
  apply Subtype.ext; ext x
  rw [push_mem]
  rfl

theorem push_inv_eq (a : M ≃ₐ[K0] M) {X Y : HPlace k M} (h : HPlace.push (ofAlg (k := k) a) X = Y) :
    HPlace.push (ofAlg (k := k) a⁻¹) Y = X := by
  rw [← h, ← push_mul, inv_mul_cancel, push_one]

open Classical in
theorem card_eq [IsGalois K0 M] (X Y X' Y' : HPlace k M)
    (h1 : res (K0 := K0) X' = res X) (h2 : res (K0 := K0) Y = res Y') :
    (Finset.univ.filter (fun γ : M ≃ₐ[K0] M => HPlace.push (ofAlg (k := k) γ) X = Y)).card =
      (Finset.univ.filter (fun γ : M ≃ₐ[K0] M => HPlace.push (ofAlg (k := k) γ) X' = Y')).card := by
  classical
  obtain ⟨α, hα⟩ := trans X' X h1
  obtain ⟨β, hβ⟩ := trans Y Y' h2
  have hα' := push_inv_eq α hα
  refine Finset.card_nbij' (fun γ => β * γ * α) (fun γ => β⁻¹ * γ * α⁻¹) ?_ ?_ ?_ ?_
  · intro γ hγ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hγ ⊢
    rw [push_mul, push_mul, hα, hγ, hβ]
  · intro γ hγ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hγ ⊢
    rw [push_mul, push_mul, hα', hγ, push_inv_eq β hβ]
  · intro γ _
    simp only [mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left]
  · intro γ _
    simp only [mul_assoc, inv_mul_cancel, mul_one, mul_inv_cancel_left]

theorem fixed_sub (φ : ConstantPreservingAut₃ k M) (ψ : ConstantPreservingAut₃ k K0)
    (hφψ : ∀ x : K0, φ.σ (algebraMap K0 M x) = algebraMap K0 M (ψ.σ x)) (j : ℕ)
    (γ : M ≃ₐ[K0] M) (W : HPlace k M) (hW : W ∈ PlacesFixedByIterate (constantAutComp₂ (ofAlg (k := k) γ) (constantAutPow φ j)) 1) :
    HPlace.push (ofAlg (k := k) γ) ((HPlace.push φ)^[j] W) = W ∧ res (K0 := K0) W ∈ PlacesFixedByIterate ψ j := by
  have h0 : HPlace.push (ofAlg (k := k) γ) ((HPlace.push φ)^[j] W) = W := by
    have h : (HPlace.push (constantAutComp₂ (ofAlg (k := k) γ) (constantAutPow φ j)))^[1] W = W := hW
    rw [Function.iterate_one, PlacesOverFiniteExtension.push_constantAut_mul, PlacesOverFiniteExtension.push_constantAut_pow_apply] at h
    exact h
  refine ⟨h0, ?_⟩
  have h := congrArg (res (K0 := K0)) h0
  rw [res_push_alg, res_iter φ ψ hφψ] at h
  exact h

theorem count [IsGalois K0 M] (φ : ConstantPreservingAut₃ k M) (ψ : ConstantPreservingAut₃ k K0)
    (hφψ : ∀ x : K0, φ.σ (algebraMap K0 M x) = algebraMap K0 M (ψ.σ x)) (j : ℕ)
    (hN : (PlacesFixedByIterate ψ j).Finite) :
    (∀ γ : M ≃ₐ[K0] M, (PlacesFixedByIterate (constantAutComp₂ (ofAlg (k := k) γ) (constantAutPow φ j)) 1).Finite) ∧
      ∑ γ : M ≃ₐ[K0] M, (PlacesFixedByIterate (constantAutComp₂ (ofAlg (k := k) γ) (constantAutPow φ j)) 1).ncard =
        Fintype.card (M ≃ₐ[K0] M) * (PlacesFixedByIterate ψ j).ncard := by
  classical
  set T : Set (HPlace k M) := {W | res (K0 := K0) W ∈ PlacesFixedByIterate ψ j} with hTdef
  have hT : T.Finite := by
    have e : T = ⋃ V ∈ PlacesFixedByIterate ψ j, {W : HPlace k M | res (K0 := K0) W = V} := by
      ext W; simp [T]
    rw [e]; exact hN.biUnion fun V _ => fib_finite V
  have hsub : ∀ γ, PlacesFixedByIterate (constantAutComp₂ (ofAlg (k := k) γ) (constantAutPow φ j)) 1 ⊆ T :=
    fun γ W hW => (fixed_sub φ ψ hφψ j γ W hW).2
  refine ⟨fun γ => hT.subset (hsub γ), ?_⟩
  let P : (M ≃ₐ[K0] M) → HPlace k M → Prop :=
    fun γ W => HPlace.push (ofAlg (k := k) γ) ((HPlace.push φ)^[j] W) = W
  have hc : ∀ γ, (PlacesFixedByIterate (constantAutComp₂ (ofAlg (k := k) γ) (constantAutPow φ j)) 1).ncard =
      (hT.toFinset.filter (fun W => P γ W)).card := by
    intro γ
    rw [← Set.ncard_coe_finset]
    congr 1
    ext W
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    constructor
    · intro hW; exact ⟨hsub γ hW, (fixed_sub φ ψ hφψ j γ W hW).1⟩
    · rintro ⟨_, h⟩
      change (HPlace.push (constantAutComp₂ (ofAlg (k := k) γ) (constantAutPow φ j)))^[1] W = W
      rw [Function.iterate_one, PlacesOverFiniteExtension.push_constantAut_mul, PlacesOverFiniteExtension.push_constantAut_pow_apply]
      exact h
  simp_rw [hc, Finset.card_filter]
  rw [Finset.sum_comm]
  let E : HPlace k K0 → HPlace k M := fun V => Classical.choose (exists_over (M := M) V)
  have hE : ∀ V, res (K0 := K0) (E V) = V := fun V => Classical.choose_spec (exists_over (M := M) V)
  have step : ∀ W ∈ hT.toFinset, (∑ γ : M ≃ₐ[K0] M, if P γ W then 1 else 0) =
      ∑ γ : M ≃ₐ[K0] M, if HPlace.push (ofAlg (k := k) γ) (E (res (K0 := K0) W)) = W then 1 else 0 := by
    intro W hW
    rw [Set.Finite.mem_toFinset] at hW
    rw [← Finset.card_filter, ← Finset.card_filter]
    refine card_eq _ _ _ _ ?_ rfl
    rw [hE, res_iter φ ψ hφψ]
    exact hW.symm
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  have step2 : ∀ γ : M ≃ₐ[K0] M, (∑ W ∈ hT.toFinset,
      if HPlace.push (ofAlg (k := k) γ) (E (res (K0 := K0) W)) = W then 1 else 0) = (PlacesFixedByIterate ψ j).ncard := by
    intro γ
    rw [← Finset.card_filter, Set.ncard_eq_toFinset_card _ hN]
    refine Finset.card_nbij' (fun W => res (K0 := K0) W)
      (fun V => HPlace.push (ofAlg (k := k) γ) (E V)) ?_ ?_ ?_ ?_
    · intro W hW
      simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hW
      simp only [Finset.coe_filter, Set.Finite.coe_toFinset, Set.mem_setOf_eq]
      exact hW.1
    · intro V hV
      simp only [Set.Finite.coe_toFinset] at hV
      simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
      refine ⟨?_, ?_⟩
      · show res (K0 := K0) (HPlace.push (ofAlg (k := k) γ) (E V)) ∈ PlacesFixedByIterate ψ j
        rw [res_push_alg, hE]; exact hV
      · rw [res_push_alg, hE]
    · intro W hW
      simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq] at hW
      exact hW.2
    · intro V _
      simp only
      rw [res_push_alg, hE]
  rw [Finset.sum_congr rfl fun γ _ => step2 γ, Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem down_finite [IsGalois K0 M] (φ : ConstantPreservingAut₃ k M) (ψ : ConstantPreservingAut₃ k K0)
    (hφψ : ∀ x : K0, φ.σ (algebraMap K0 M x) = algebraMap K0 M (ψ.σ x)) (j : ℕ)
    (hup : ∀ γ : M ≃ₐ[K0] M, (PlacesFixedByIterate (constantAutComp₂ (ofAlg (k := k) γ) (constantAutPow φ j)) 1).Finite) :
    (PlacesFixedByIterate ψ j).Finite := by
  have hU : (⋃ γ : M ≃ₐ[K0] M, PlacesFixedByIterate (constantAutComp₂ (ofAlg (k := k) γ) (constantAutPow φ j)) 1).Finite :=
    Set.finite_iUnion hup
  refine (hU.image (res (K0 := K0))).subset ?_
  intro V hV
  obtain ⟨W, hW⟩ := exists_over (M := M) V
  have h1 : res (K0 := K0) ((HPlace.push φ)^[j] W) = res W := by
    rw [res_iter φ ψ hφψ, hW]; exact hV
  obtain ⟨γ, hγ⟩ := trans ((HPlace.push φ)^[j] W) W h1
  refine ⟨W, Set.mem_iUnion.2 ⟨γ, ?_⟩, hW⟩
  change (HPlace.push (constantAutComp₂ (ofAlg (k := k) γ) (constantAutPow φ j)))^[1] W = W
  rw [Function.iterate_one, PlacesOverFiniteExtension.push_constantAut_mul, PlacesOverFiniteExtension.push_constantAut_pow_apply]
  exact hγ

end TwistedFixedPlaceCount

open B WeilBoundSetting FixedPlaceAsymptotics

theorem galois_fixed_place_count_of_finite : FixedPlaceAsymptotics.GaloisFixedPlaceCountOfFinite := by
  intro k K0 M _ _ _ _ _ _ _ _ _ φ ψ hφψ j _ hup
  have hN := TwistedFixedPlaceCount.down_finite φ ψ hφψ j hup
  exact ⟨hN, (TwistedFixedPlaceCount.count φ ψ hφψ j hN).2⟩

end G
end PadicSections
