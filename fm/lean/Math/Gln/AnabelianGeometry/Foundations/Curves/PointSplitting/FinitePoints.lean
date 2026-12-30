import Gln.AnabelianGeometry.Foundations.Curves.PointSplitting.FromFiniteness
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Points

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData

theorem finite_setOf_pow_eq_self (F : Type) [Field F] (Q : ℕ) (hQ : 2 ≤ Q) : {z : F | z ^ Q = z}.Finite := by
  have h := Polynomial.finite_setOfPred_isRoot (FiniteField.X_pow_card_sub_X_ne_zero F (p := Q) (by omega))
  refine h.subset fun z hz => ?_
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X] at hz ⊢
  rw [hz, sub_self]

theorem finite_algHom_adjoin_triple_pow_eq_self {k L A : Type} [Field k] [Field L] [Algebra k L] [CommRing A] [Algebra k A]
    (a b c : A) (Q : ℕ) (hQ : 2 ≤ Q) :
    Finite {φ : Algebra.adjoin k {a, b, c} →ₐ[k] L // ∀ z, φ z ^ Q = φ z} := by
  let g : Fin 3 → Algebra.adjoin k {a, b, c} := ![⟨a, Algebra.subset_adjoin (by simp)⟩,
    ⟨b, Algebra.subset_adjoin (by simp)⟩, ⟨c, Algebra.subset_adjoin (by simp)⟩]
  have hfin := (finite_setOf_pow_eq_self L Q hQ).to_subtype
  let F : {φ : Algebra.adjoin k {a, b, c} →ₐ[k] L // ∀ z, φ z ^ Q = φ z} →
      (Fin 3 → {z : L | z ^ Q = z}) := fun φ j => ⟨φ.1 (g j), φ.2 _⟩
  refine Finite.of_injective F ?_
  intro φ ψ h
  apply Subtype.ext
  apply AlgHom.ext_of_adjoin_eq_top (Algebra.adjoin_adjoin_coe_preimage (R := k) (s := {a, b, c}))
  intro z hz
  have e := fun j => congrArg Subtype.val (congrFun h j)
  simp only [F] at e
  simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with hz | hz | hz
  · have : z = g 0 := Subtype.ext hz
    rw [this]; exact e 0
  · have : z = g 1 := Subtype.ext hz
    rw [this]; exact e 1
  · have : z = g 2 := Subtype.ext hz
    rw [this]; exact e 2

theorem rationalPointsOffExceptionalFinite_of (hO : ModelConstruction.PointsAsAlgebraHoms) : RationalPointsOffExceptionalFinite := by
  intro p _ K _ X hX y Fs th hMD Q hQ
  have : Finite X.k := hX.1
  have : CharP X.k p := hX.2.1
  obtain ⟨e, -⟩ := hO p X.k K hX.2.2.1 y Fs th hMD Q (by omega)
  have := finite_algHom_adjoin_triple_pow_eq_self (k := X.k) (L := AlgebraicClosure X.k) y (LinearFactorProduct₃ y Fs)⁻¹ th Q hQ
  exact Set.finite_coe_iff.1 (Finite.of_equiv _ e.symm)

end Hzk
end G
end PadicSections
