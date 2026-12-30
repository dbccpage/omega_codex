import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.BoundedCoordinates.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.Scaling
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.IntegralOverGauss
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.MonogenicModel.Transcendence

noncomputable section

namespace PadicSections
namespace G

open Polynomial IntermediateField IntermediateField.algebraAdjoinAdjoin

theorem GrdNineCCutBasis_holds : IntegralClosurePolynomialBasis := by
  intro k₁ L _ _ _ p O z hS
  classical
  have hT := hS.2.2.2.2.2.1
  have : IsAlgClosed k₁ := hS.1
  have hsep := hS.2.2.2.2.2.2
  have : FiniteDimensional k₁⟮z⟯ L := KummerReductionSourceData.finiteDimensional_adjoin_of_isSeparable₂ hS.2.2.2.2.1 z hsep
  let A := Algebra.adjoin k₁ ({z} : Set L)
  let e : k₁[X] ≃+* A := (Polynomial.algEquivOfTranscendental k₁ z hT).toRingEquiv
  let i1 : Algebra k₁[X] k₁⟮z⟯ := ((algebraMap A k₁⟮z⟯).comp e.symm.symm.toRingHom).toAlgebra
  have : IsFractionRing k₁[X] k₁⟮z⟯ :=
    (IsFractionRing.isFractionRing_iff_of_base_ringEquiv (S := k₁⟮z⟯) (h := e.symm)).1 inferInstance
  let i2 : Algebra k₁[X] L := ((algebraMap A L).comp e.toRingHom).toAlgebra
  have : IsScalarTower k₁[X] k₁⟮z⟯ L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have he : ∀ q : k₁[X], algebraMap k₁[X] L q = aeval z q := fun q =>
    (Polynomial.aeval_algHom_apply A.val _ q).symm
  have : Module.IsTorsionFree k₁[X] L :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (fun a b h => e.injective (Subtype.ext h))
  let C := integralClosure k₁[X] L
  have : Module.Free k₁[X] C := IsIntegralClosure.module_free k₁[X] k₁⟮z⟯ L C
  have : Module.Finite k₁[X] C := IsIntegralClosure.finite k₁[X] k₁⟮z⟯ L C
  let bs := (Module.Free.chooseBasis k₁[X] C).reindex (Fintype.equivFin _)
  obtain ⟨ι, hι, Wv, Fb, hF, hA', res, hD, -⟩ := GrdDataEx_holds k₁ L p O z hS
  have exists_pow_mul_mem₂ := GrdNineBLiftA_scale O z Wv hD.2.1 hD.2.2.1 hsep
  choose a ha0 ha using fun j => exists_pow_mul_mem₂ ((bs j : C) : L)
  have hIA : ∀ x : L, IsIntegral k₁[X] x → IsIntegral A x := by
    rintro x ⟨q, hqm, hq⟩
    exact ⟨q.map e.toRingHom, hqm.map _, by rw [Polynomial.eval₂_map]; exact hq⟩
  have hval : ∀ w : C, ((w : C) : L) = C.val w := fun w => rfl
  have hsumC : ∀ c : Fin _ → k₁[X], ((∑ j, c j • bs j : C) : L) =
      ∑ j, aeval z (c j) * ((bs j : C) : L) := by
    intro c
    rw [hval, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, ← he]; rfl
  refine ⟨_, fun j => a j • ((bs j : C) : L), fun j => ⟨?_, ha j⟩, ?_, ?_⟩
  · exact (hIA _ ((mem_integralClosure_iff _ _).1 (bs j).2)).smul (a j)
  · intro x hx
    have hxC : x ∈ C := (mem_integralClosure_iff _ _).2
      (GrdNineBIntB_lift e.toRingHom e.surjective (RingHom.ext fun _ => rfl) hx)
    refine ⟨fun j => Polynomial.C (a j)⁻¹ * bs.repr ⟨x, hxC⟩ j, ?_⟩
    have h2 : x = ∑ j, aeval z (bs.repr ⟨x, hxC⟩ j) * ((bs j : C) : L) := by
      rw [← hsumC, bs.sum_repr]
    refine h2.trans (Finset.sum_congr rfl (fun j _ => ?_))
    have hne : algebraMap k₁ L (a j) ≠ 0 := (_root_.map_ne_zero _).2 (ha0 j)
    dsimp only
    rw [map_mul, aeval_C, Algebra.smul_def, map_inv₀]
    field_simp
  · intro P hP j
    have hw : (∑ j, (P j * Polynomial.C (a j)) • bs j : C) = 0 := by
      apply Subtype.ext
      rw [hsumC]
      show _ = (0 : L)
      rw [← hP]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only
      rw [map_mul, aeval_C, Algebra.smul_def]; ring
    have h := Fintype.linearIndependent_iff.1 bs.linearIndependent _ hw j
    exact (mul_eq_zero.1 h).resolve_right (Polynomial.C_ne_zero.2 (ha0 j))
