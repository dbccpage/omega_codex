import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.OpenSubgroupStabilizer

noncomputable section

namespace PadicSections
namespace G

theorem finite_quotient_of_isOpen_algEquiv {F A : Type} [Field F] [Field A] [Algebra F A] [IsAlgClosed A]
    [Algebra.IsAlgebraic F A] (M : Subgroup (A ≃ₐ[F] A)) (hM : IsOpen (M : Set (A ≃ₐ[F] A))) :
    Finite ((A ≃ₐ[F] A) ⧸ M) := by
  obtain ⟨γ, -, hγ⟩ := exists_separable_stabilizer_eq M hM
  have hi : IsIntegral F γ := Algebra.IsIntegral.isIntegral γ
  let f : (A ≃ₐ[F] A) ⧸ M → (minpoly F γ).rootSet A := fun q =>
    ⟨(Quotient.out q : A ≃ₐ[F] A) γ, by
      rw [Polynomial.mem_rootSet]
      refine ⟨minpoly.ne_zero hi, ?_⟩
      rw [← AlgEquiv.coe_algHom, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  apply Finite.of_injective f
  intro q1 q2 h
  have h1 : (Quotient.out q1 : A ≃ₐ[F] A) γ = (Quotient.out q2 : A ≃ₐ[F] A) γ :=
    congrArg Subtype.val h
  have h2 : (Quotient.out q1 : A ≃ₐ[F] A)⁻¹ * Quotient.out q2 ∈ M := by
    rw [← hγ, AlgEquiv.mul_apply, ← h1, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  rw [← QuotientGroup.out_eq' q1, ← QuotientGroup.out_eq' q2]
  exact QuotientGroup.eq.mpr h2
