import Gln.AnabelianGeometry.Foundations.Statements.DigitWordLemma.WordCharacter

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {W : Type} [CommRing W] {pW : W} {Sg : Type} (Mt : Model W pW Sg) (κ : ℕ)
  {G : Type} [Group G] [Fintype G] (ac : ∀ κ, G →* (Mt.A κ ≃ₗ[PowerQuotientRing W pW κ] Mt.A κ))

def ModelMonoidAlgebraAction (Φ : MonoidAlgebra W G) (a : Mt.A κ) : Mt.A κ :=
  Φ.coeff.sum (fun g w => (Ideal.Quotient.mk (Ideal.span {pW ^ κ}) w) • ac κ g a)

theorem modelMonoidAlgebraAction_add (Φ Ψ : MonoidAlgebra W G) (a : Mt.A κ) :
    ModelMonoidAlgebraAction Mt κ ac (Φ + Ψ) a = ModelMonoidAlgebraAction Mt κ ac Φ a + ModelMonoidAlgebraAction Mt κ ac Ψ a := by
  unfold ModelMonoidAlgebraAction
  rw [MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun g => by simp) (fun g w1 w2 => by rw [map_add, add_smul])

theorem modelMonoidAlgebraAction_zero (a : Mt.A κ) : ModelMonoidAlgebraAction Mt κ ac 0 a = 0 := by
  unfold ModelMonoidAlgebraAction; simp

theorem modelMonoidAlgebraAction_single (g : G) (w : W) (a : Mt.A κ) :
    ModelMonoidAlgebraAction Mt κ ac (MonoidAlgebra.single g w) a =
      (Ideal.Quotient.mk (Ideal.span {pW ^ κ}) w) • ac κ g a := by
  unfold ModelMonoidAlgebraAction
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

theorem modelMonoidAlgebraAction_apply_add (Φ : MonoidAlgebra W G) (a b : Mt.A κ) :
    ModelMonoidAlgebraAction Mt κ ac Φ (a + b) = ModelMonoidAlgebraAction Mt κ ac Φ a + ModelMonoidAlgebraAction Mt κ ac Φ b := by
  unfold ModelMonoidAlgebraAction
  rw [← Finsupp.sum_add]
  congr 1; funext g w
  rw [map_add, smul_add]

theorem modelMonoidAlgebraAction_apply_zero (Φ : MonoidAlgebra W G) : ModelMonoidAlgebraAction Mt κ ac Φ 0 = 0 := by
  unfold ModelMonoidAlgebraAction; simp

theorem modelMonoidAlgebraAction_smul (c : W) (Φ : MonoidAlgebra W G) (a : Mt.A κ) :
    ModelMonoidAlgebraAction Mt κ ac (c • Φ) a = (Ideal.Quotient.mk (Ideal.span {pW ^ κ}) c) • ModelMonoidAlgebraAction Mt κ ac Φ a := by
  unfold ModelMonoidAlgebraAction
  rw [MonoidAlgebra.coeff_smul, Finsupp.sum_smul_index (by simp), Finsupp.smul_sum]
  congr 1; funext g w
  rw [map_mul, mul_smul]

def ModelMonoidAlgebraActionHom (a : Mt.A κ) : MonoidAlgebra W G →+ Mt.A κ where
  toFun Φ := ModelMonoidAlgebraAction Mt κ ac Φ a
  map_zero' := modelMonoidAlgebraAction_zero Mt κ ac a
  map_add' Φ Ψ := modelMonoidAlgebraAction_add Mt κ ac Φ Ψ a


end

end Hzk
end G
end PadicSections
