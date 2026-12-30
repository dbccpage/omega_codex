import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.InvariantLinearity
import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.Part02
import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.WordCharacterInvariance
import Gln.AnabelianGeometry.Foundations.Curves.GaloisSymmetry.Divisibility

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
  [Finite X.k] (Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X))
  (Kt : IntermediateField K (AlgebraicClosure K)) (yt : Kt) (Fs : Finset X.k) (ht : Idx X.J X.t → Kt)
  (ist : Idx X.J X.t) (b : ℕ) (rd : ∀ κ, Gt.A (κ + 1) →+* Kt)
  (act : ∀ κ, (Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt) →* (Gt.A κ ≃ₐ[Wkk X om κ] Gt.A κ))
  (hu : ∀ κ, Idx X.J X.t → (Gt.A κ)ˣ) (j : Fin X.J)

theorem mk_smul_eq_algebraMap_mul (κ : ℕ) (w : WittRingOfSource X om) (x : Gt.toModel.A κ) :
    (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ}) w) • x =
      algebraMap (Wkk X om κ) (Gt.A κ) (Ideal.Quotient.mk _ w) * @id (Gt.A κ) x :=
  Algebra.smul_def (A := Gt.A κ) (Ideal.Quotient.mk _ w) (@id (Gt.A κ) x)

theorem algebraMap_mk_prime_pow (κ κ₁ : ℕ) :
    algebraMap (Wkk X om (κ + 1)) (Gt.A (κ + 1)) (Ideal.Quotient.mk _ ((p : WittRingOfSource X om) ^ κ₁)) =
      (p : Gt.A (κ + 1)) ^ κ₁ := by
  rw [map_pow, map_pow, algebraMap_mk_p_eq_natCast_level]

theorem act_eval_map_eq_self (hG : IsGaloisCoverData X om Gt Kt yt Fs ht ist b rd act hu) (κ : ℕ)
    (D : Polynomial (Wkk X om (κ + 1))) (g : ScalingSubgroup X Kt yt ht) :
    act (κ + 1) g.1 ((D.map (algebraMap _ (Gt.A (κ + 1)))).eval (Gt.D (κ + 1)).y) =
      (D.map (algebraMap _ (Gt.A (κ + 1)))).eval (Gt.D (κ + 1)).y := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hact, -, -⟩ := hG κ
  rw [Polynomial.eval_map_algebraMap]
  rw [← Polynomial.aeval_algHom_apply (act (κ + 1) g.1) (Gt.D (κ + 1)).y D, (hact g.1).1]

end

end Hzk
end G
end PadicSections
