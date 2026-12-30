import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.Roots
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.CoefficientsKey

noncomputable section

namespace PadicSections
namespace G

open Polynomial IntermediateField

open scoped Classical in
def MinpolyRootFinset (F M : Type) [Field F] [Field M] [Algebra F M] (y : M) : Finset M :=
  ((minpoly F y).aroots M).toFinset

theorem mem_minpolyRootFinset_iff {F M : Type} [Field F] [Field M] [Algebra F M] [Algebra.IsAlgebraic F M]
    (y w : M) : w ∈ MinpolyRootFinset F M y ↔ aeval w (minpoly F y) = 0 := by
  classical
  unfold MinpolyRootFinset
  rw [Multiset.mem_toFinset, mem_aroots]
  exact ⟨fun h => h.2, fun h => ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral y), h⟩⟩

theorem exists_adjoin_simple_eq_of_isSeparable {F M : Type} [Field F] [Field M] [Algebra F M] (E : IntermediateField F M)
    [FiniteDimensional F E] [Algebra.IsSeparable F E] : ∃ y : M, F⟮y⟯ = E := by
  obtain ⟨α, h⟩ := Field.exists_primitive_element F E
  exact ⟨α, by simpa only [lift_adjoin_simple, lift_top] using congr_arg lift h⟩

theorem liftContinuity_keyGal {F M : Type} [Field F] [Field M] [Algebra F M] [IsGalois F M]
    (E : IntermediateField F M) [FiniteDimensional F E] (K : IntermediateField F M) :
    ∃ X : Finset M, (∀ x ∈ X, x ∈ K) ∧ ∀ τ0 : M ≃+* M, (∀ x ∈ X, τ0 x = x) →
      ∃ τ : M ≃+* M, (∀ x ∈ K, τ0 x ∈ K → τ x = τ0 x) ∧
        ∀ g g' : M ≃ₐ[F] M, (∀ x, g' x = τ (g (τ.symm x))) → g' * g⁻¹ ∈ E.fixingSubgroup := by
  classical
  haveI : Algebra.IsSeparable F E := Algebra.isSeparable_tower_bot_of_isSeparable F E M
  obtain ⟨y, hy⟩ := exists_adjoin_simple_eq_of_isSeparable E
  let R := MinpolyRootFinset F M y
  let N := IntermediateField.adjoin F (R : Set M)
  haveI : FiniteDimensional F N :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  haveI : Algebra.IsSeparable F N := Algebra.isSeparable_tower_bot_of_isSeparable F N M
  obtain ⟨z, hz⟩ := exists_adjoin_simple_eq_of_isSeparable N
  have hP : ∀ r ∈ R, ∃ P : F[X], aeval z P = r := fun r hr =>
    exists_aeval_eq_of_mem_adjoin_simple₂ (Algebra.IsAlgebraic.isAlgebraic z)
      (by rw [hz]; exact IntermediateField.subset_adjoin F _ hr)
  choose! P hP using hP
  let q := minpoly K z
  let Xq : Finset M := q.support.image (fun n => algebraMap K M (q.coeff n))
  let XP : Finset M :=
    R.biUnion (fun r => (P r).support.image (fun n => algebraMap F M ((P r).coeff n)))
  refine ⟨Xq ∪ XP, ?_, fun τ0 hτ0 => ?_⟩
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hx
      exact (q.coeff n).2
    · obtain ⟨r, -, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hx
      exact K.algebraMap_mem _
  · have hroot : aeval (τ0 z) q = 0 :=
      aeval_map_eq_zero_of_fixes_coeff q z τ0 (fixes_coeff_of_fixes_coeff_support q (Xq ∪ XP)
        (fun n hn => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn)) τ0 hτ0)
        (minpoly.aeval K z)
    obtain ⟨g, hgK, hgz⟩ := exists_algEquiv_fixing_apply_eq_root K z (τ0 z) hroot
    let τ : M ≃+* M := τ0.trans g.symm.toRingEquiv
    have hτ : ∀ x, τ x = g.symm (τ0 x) := fun x => rfl
    have hτz : τ z = z := by rw [hτ, ← hgz, AlgEquiv.symm_apply_apply]
    have hτR : ∀ r ∈ R, τ r = r := by
      intro r hr
      rw [← hP r hr, ringEquiv_aeval_of_fixes_coeff (P r) z τ ?_, hτz]
      intro n
      by_cases hn : n ∈ (P r).support
      · rw [hτ, hτ0 _ (Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨r, hr, Finset.mem_image_of_mem _ hn⟩)), AlgEquiv.commutes]
      · rw [Polynomial.notMem_support_iff.1 hn, map_zero, map_zero]
    refine ⟨τ, fun x _ hx => ?_, fun g1 g1' hc => ?_⟩
    · rw [hτ]
      exact (AlgEquiv.symm_apply_eq g).2 (hgK _ hx).symm
    · have hw : g1⁻¹ y ∈ R := by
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
