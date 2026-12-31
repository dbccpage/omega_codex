import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Smoothness.JacobianCriterion

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ErasingExistenceDerivation
open IsLocalRing ArtinAllFields.EF ArtinAllFields.EF.Smo Filter Topology

variable {T D : Type} [CommRing T] [CommRing D] [IsLocalRing T] [IsLocalRing D]
  {φ : T →+* D} [IsLocalHom φ] {δ : T → D} (hδ : Der φ δ)

theorem phi_pow_mem (j : ℕ) {x : T} (hx : x ∈ maximalIdeal T ^ j) : φ x ∈ maximalIdeal D ^ j := by
  have h1 : maximalIdeal T ≤ (maximalIdeal D).comap φ := fun y hy => map_nonunit φ y hy
  exact Ideal.le_comap_pow φ j (Ideal.pow_right_mono h1 j hx)

include hδ

theorem der_pow_mem (k : ℕ) {a : T} (ha : a ∈ maximalIdeal T ^ (k + 1)) :
    δ a ∈ maximalIdeal D ^ k * Ideal.span (Set.range δ) := by
  induction k generalizing a with
  | zero => rw [pow_zero, one_mul]; exact Ideal.subset_span ⟨a, rfl⟩
  | succ k ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) (fun x y hx hy => ?_)
    · rw [hδ.mul]
      refine add_mem (Ideal.mul_mem_mul (phi_pow_mem (k + 1) hx) (Ideal.subset_span ⟨y, rfl⟩)) ?_
      have hφy : φ y ∈ maximalIdeal D := map_nonunit φ y hy
      rw [pow_succ', mul_assoc]
      exact Ideal.mul_mem_mul hφy (ih hx)
    · rw [hδ.add]; exact add_mem hx hy

theorem der_smul_mem (k : ℕ) {N : Ideal T} {x : T} (hx : x ∈ maximalIdeal T ^ (k + 1) • N) :
    δ x ∈ maximalIdeal D ^ k * Ideal.span (Set.range δ) := by
  refine Submodule.smul_induction_on hx (fun a ha y _ => ?_) (fun x y hx hy => ?_)
  · rw [smul_eq_mul, hδ.mul]
    refine add_mem (Ideal.mul_mem_mul (Ideal.pow_le_pow_right (Nat.le_succ k) (phi_pow_mem (k + 1) ha))
      (Ideal.subset_span ⟨y, rfl⟩)) (Ideal.mul_mem_left _ _ (der_pow_mem hδ k ha))
  · rw [hδ.add]; exact add_mem hx hy

theorem isCont_der [IsNoetherianRing D] {G : Type} [TopologicalSpace G] {f : G → T} (hf : ArtinSoluble.IsCont T f) :
    ArtinSoluble.IsCont D (δ ∘ f) := by
  obtain ⟨N, -, -, hc⟩ := hf
  refine ⟨Ideal.span (Set.range δ), IsNoetherian.noetherian _, fun t => Ideal.subset_span ⟨_, rfl⟩, fun k t => ?_⟩
  filter_upwards [hc (k + 1) t] with t' ht'
  rw [ringJacobson_eq_maximalIdeal] at ht' ⊢
  have e : δ (f t' - f t) = δ (f t') - δ (f t) := by
    have := hδ.add (f t' - f t) (f t)
    rw [sub_add_cancel] at this
    linear_combination -this
  simp only [Function.comp_apply, ← e, Ideal.smul_eq_mul]
  exact der_smul_mem hδ k ht'

end ArtinAllFieldsProofs.ErasingExistenceDerivation
