import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.LimitMatrix
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.AdicContinuity

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open TruncatedWittModel IdempotentCornerMaps

section
variable {W : Type} [CommRing W] {p : W} {Sg : Type}

theorem cornerMap_mul_eq_comp (Md : Model W p Sg) (κ : ℕ) (e a b : Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ)
    (hr : a * e = a) : cornerMap Md κ e (a * b) e = cornerMap Md κ e a e ∘ₗ cornerMap Md κ e b e := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  show e ((a * b) x) = e (a (e (b x)))
  rw [← Module.End.mul_apply a e, hr, Module.End.mul_apply]

theorem cornerMap_self_eq_id (Md : Model W p Sg) (κ : ℕ) (e : Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ) (hee : e * e = e) :
    cornerMap Md κ e e e = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨x, y, rfl⟩
  apply Subtype.ext
  show (e * e) (e y) = e y
  rw [hee, ← Module.End.mul_apply, hee]

variable (Md : Model W p Sg) (hAx : Md.IsNonemptyWordModel)
  (hfl : ∀ κ, 1 ≤ κ → Finite (PowerQuotientRing W p κ) ∧ IsLocalRing (PowerQuotientRing W p κ))
  (hc : IsAdicComplete (Ideal.span {p}) W) (e : ∀ κ, Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ)
  (he : IsWordEndomorphismFamily Md Set.univ e) (hee : ∀ κ, e κ * e κ = e κ) (rh : ℕ)
  (b : ∀ κ, Module.Basis (Fin rh) (PowerQuotientRing W p κ) (LinearMap.range (e κ)))
  (hb : ∀ κ i, Md.ps κ ((b (κ + 1) i : Md.L (κ + 1)) : Md.A (κ + 1)) = ((b κ i : Md.L κ) : Md.A κ))

def CornerMatrix (g : ∀ κ, Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ) (hg : IsWordEndomorphismFamily Md Set.univ g) :
    Matrix (Fin rh) (Fin rh) W :=
  (IdempotentTowerLimitMatrix.s2_holds W p Sg Md hAx hfl hc Set.univ e e g he he hg hee hee rh rh b b hb hb).choose

theorem cornerMatrix_spec (g : ∀ κ, Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ) (hg : IsWordEndomorphismFamily Md Set.univ g) (κ : ℕ) :
    LinearMap.toMatrix (b κ) (b κ) (cornerMap Md κ (e κ) (g κ) (e κ)) =
      (CornerMatrix Md hAx hfl hc e he hee rh b hb g hg).map (Ideal.Quotient.mk (Ideal.span {p ^ κ})) :=
  (IdempotentTowerLimitMatrix.s2_holds W p Sg Md hAx hfl hc Set.univ e e g he he hg hee hee rh rh b b hb hb).choose_spec κ

def CornerMatrixHom {Mo : Type} [Monoid Mo] (toE : Mo → ∀ κ, Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ)
    (hff : ∀ a, IsWordEndomorphismFamily Md Set.univ (toE a)) (hmul : ∀ a a' κ, toE (a * a') κ = toE a κ * toE a' κ)
    (hone : toE 1 = e) (hr : ∀ a κ, toE a κ * e κ = toE a κ) :
    Mo →* Matrix (Fin rh) (Fin rh) W where
  toFun a := CornerMatrix Md hAx hfl hc e he hee rh b hb (toE a) (hff a)
  map_one' := by
    apply matrix_eq_of_forall_map_quotient_pow_eq₂ hc
    intro κ
    rw [← cornerMatrix_spec]
    have : toE 1 κ = e κ := by rw [hone]
    rw [this, cornerMap_self_eq_id Md κ (e κ) (hee κ), LinearMap.toMatrix_id]
    exact (Matrix.map_one (n := Fin rh) (Ideal.Quotient.mk (Ideal.span {p ^ κ})) (map_zero _) (map_one _)).symm
  map_mul' a a' := by
    apply matrix_eq_of_forall_map_quotient_pow_eq₂ hc
    intro κ
    rw [← cornerMatrix_spec, Matrix.map_mul, ← cornerMatrix_spec, ← cornerMatrix_spec, hmul,
      cornerMap_mul_eq_comp Md κ _ _ _ (hr a κ), LinearMap.toMatrix_comp (b κ) (b κ) (b κ)]

theorem cornerMatrixHom_spec {Mo : Type} [Monoid Mo] (toE : Mo → ∀ κ, Md.L κ →ₗ[PowerQuotientRing W p κ] Md.L κ)
    (hff : ∀ a, IsWordEndomorphismFamily Md Set.univ (toE a)) (hmul : ∀ a a' κ, toE (a * a') κ = toE a κ * toE a' κ)
    (hone : toE 1 = e) (hr : ∀ a κ, toE a κ * e κ = toE a κ) (a : Mo) (κ : ℕ) :
    LinearMap.toMatrix (b κ) (b κ) (cornerMap Md κ (e κ) (toE a κ) (e κ)) =
      (CornerMatrixHom Md hAx hfl hc e he hee rh b hb toE hff hmul hone hr a).map
        (Ideal.Quotient.mk (Ideal.span {p ^ κ})) :=
  cornerMatrix_spec Md hAx hfl hc e he hee rh b hb (toE a) (hff a) κ

end

end Hzk
end G
end PadicSections
