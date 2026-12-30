import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftSections.Compactness

noncomputable section

namespace PadicSections
namespace G

open Polynomial IntermediateField

theorem finite_detection_mem_fixingSubgroup_key {F M : Type} [Field F] [Field M] [Algebra F M] [IsGalois F M]
    [CompactSpace (M ≃ₐ[F] M)] (W : ValuationSubring M)
    (hW : ∀ σ : M ≃ₐ[F] M, (∀ a, σ a ∈ W ↔ a ∈ W) → σ = 1)
    (E : IntermediateField F M) [FiniteDimensional F E] :
    ∃ X : Finset F, ∀ τ : M ≃+* M, (∀ c ∈ X, τ (algebraMap F M c) = algebraMap F M c) →
      (∀ m, τ m ∈ W ↔ m ∈ W) →
      ∀ g1 g1' : M ≃ₐ[F] M, (∀ x, g1' x = τ (g1 (τ.symm x))) → g1' * g1⁻¹ ∈ E.fixingSubgroup := by
  classical
  haveI : Algebra.IsSeparable F E := Algebra.isSeparable_tower_bot_of_isSeparable F E M
  obtain ⟨y, hy⟩ := exists_adjoin_simple_eq_of_isSeparable E
  let R := MinpolyRootFinset F M y
  let N := IntermediateField.adjoin F (R : Set M)
  haveI : FiniteDimensional F N :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  obtain ⟨Y, hY⟩ := exists_finite_detects_fixingSubgroup W hW N
  let N' := IntermediateField.adjoin F ((R ∪ Y : Finset M) : Set M)
  haveI : FiniteDimensional F N' :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  haveI : Algebra.IsSeparable F N' := Algebra.isSeparable_tower_bot_of_isSeparable F N' M
  obtain ⟨z, hz⟩ := exists_adjoin_simple_eq_of_isSeparable N'
  have hP : ∀ r ∈ R ∪ Y, ∃ P : F[X], aeval z P = r := fun r hr =>
    exists_aeval_eq_of_mem_adjoin_simple₂ (Algebra.IsAlgebraic.isAlgebraic z)
      (by rw [hz]; exact IntermediateField.subset_adjoin F _ (Finset.mem_coe.2 hr))
  choose! P hP using hP
  let q := minpoly F z
  let X : Finset F := q.support.image q.coeff ∪
    (R ∪ Y).biUnion (fun r => (P r).support.image (P r).coeff)
  refine ⟨X, fun τ hτX hτW g1 g1' hc => ?_⟩
  have hτc : ∀ Q : F[X], (∀ n ∈ Q.support, Q.coeff n ∈ X) →
      ∀ n, τ (algebraMap F M (Q.coeff n)) = algebraMap F M (Q.coeff n) := by
    intro Q hQ n
    by_cases hn : n ∈ Q.support
    · exact hτX _ (hQ n hn)
    · rw [Polynomial.notMem_support_iff.1 hn, map_zero, map_zero]
  have hroot : aeval (τ z) q = 0 :=
    aeval_map_eq_zero_of_fixes_coeff q z τ (hτc q (fun n hn => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn)))
      (minpoly.aeval F z)
  obtain ⟨g, hgz⟩ := exists_algEquiv_of_aeval_minpoly_eq_zero z (τ z) hroot
  have hτr : ∀ r ∈ R ∪ Y, τ r = g r := by
    intro r hr
    rw [← hP r hr, ringEquiv_aeval_of_fixes_coeff (P r) z τ (hτc (P r) (fun n hn => Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨r, hr, Finset.mem_image_of_mem _ hn⟩))), ← hgz]
    exact Polynomial.aeval_algHom_apply g.toAlgHom z (P r)
  have hgN : g ∈ N.fixingSubgroup := hY g (fun m hm => by
    have h := hτW m
    rw [hτr m (Finset.mem_union_right _ hm)] at h
    exact h)
  have hτR : ∀ r ∈ R, τ r = r := fun r hr => by
    rw [hτr r (Finset.mem_union_left _ hr)]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hgN r
      (IntermediateField.subset_adjoin F _ (Finset.mem_coe.2 hr))
  have hw : g1⁻¹ y ∈ R := by
    rw [mem_minpolyRootFinset_iff]
    rw [show g1⁻¹ y = (g1⁻¹ : M ≃ₐ[F] M).toAlgHom y from rfl, Polynomial.aeval_algHom_apply,
      minpoly.aeval, map_zero]
  have hyR : y ∈ R := by rw [mem_minpolyRootFinset_iff]; exact minpoly.aeval F y
  have hsw : τ.symm (g1⁻¹ y) = g1⁻¹ y := by
    rw [RingEquiv.symm_apply_eq]; exact (hτR _ hw).symm
  have hyy : (g1' * g1⁻¹) y = y := by
    rw [AlgEquiv.mul_apply, hc, hsw]
    rw [show g1 (g1⁻¹ y) = y from AlgEquiv.apply_symm_apply g1 y]
    exact hτR y hyR
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  rw [← hy] at hx
  obtain ⟨Q, rfl⟩ := exists_aeval_eq_of_mem_adjoin_simple₂ (Algebra.IsAlgebraic.isAlgebraic y) hx
  rw [show (g1' * g1⁻¹) (aeval y Q) = (g1' * g1⁻¹).toAlgHom (aeval y Q) from rfl,
    ← Polynomial.aeval_algHom_apply]
  exact congrArg (fun t => aeval t Q) hyy

end G
end PadicSections
