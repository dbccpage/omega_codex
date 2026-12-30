import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.LogarithmicForms.MobiusDerivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LogarithmicDerivatives.Main

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers
noncomputable section

open Polynomial AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F] (α : k)

variable (F) in
def deC : F := -(algebraMap (RatFunc k) F RatFunc.X - algebraMap k F α) ^ 2

def placeInInvertedCoord (Q : Place k F) : Place k (invertedCoordField F α) := Q
def toInvertedCoordField₂ (z : F) : invertedCoordField F α := z

variable (F) in
def invertedCoordDerivation : Derivation k F F := dx k (invertedCoordField F α)

theorem deC_ne_zero₂ : deC F α ≠ 0 := neg_ne_zero.2 (pow_ne_zero _ (algebraMap_X_sub_algebraMap_ne_zero α))

theorem ordw_placeInInvertedCoord (Q : Place k F) (h : F) : formOrder₂ (placeInInvertedCoord α Q) (toInvertedCoordField₂ α h) = formOrder₂ Q (h / deC F α) := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm Q
  have e := ordw_eq_ord_div_dx_uniformizer (placeInInvertedCoord α Q) (t := toInvertedCoordField₂ α t) ht (toInvertedCoordField₂ α h)
  rw [e, ordw_eq_ord_div_dx_uniformizer Q ht]
  have e2 : invertedCoordDerivation F α t = deC F α * dx k F t := dx_invertedCoordField_eq α t
  show ord Q (h / invertedCoordDerivation F α t) = _
  rw [e2, div_div]

theorem resF_placeInInvertedCoord (Q : Place k F) (h : F) : placeResidue (placeInInvertedCoord α Q) (toInvertedCoordField₂ α h) = placeResidue Q (h / deC F α) := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm Q
  let R : F → k := fun f => placeResidue (placeInInvertedCoord α Q) (toInvertedCoordField₂ α f)
  have Ra : ∀ f g : F, R (f + g) = R f + R g := fun f g => resF_add_eq (placeInInvertedCoord α Q) (toInvertedCoordField₂ α f) (toInvertedCoordField₂ α g)
  have Rs : ∀ (c : k) (f : F), R (c • f) = c * R f := fun c f => resF_smul_eq (placeInInvertedCoord α Q) c (toInvertedCoordField₂ α f)
  let φ : F →ₗ[k] k :=
    { toFun := fun f => R (f * deC F α)
      map_add' := fun f g => by rw [add_mul, Ra]
      map_smul' := fun c f => by rw [smul_mul_assoc, Rs]; rfl }
  have hc := deC_ne_zero₂ (F := F) α
  have e2 : ∀ g : F, invertedCoordDerivation F α g = deC F α * dx k F g := dx_invertedCoordField_eq α
  have := eq_resF_of_regular_exact_dlog Q φ (fun f hf => ?_) (fun g => ?_) ht ?_ (h / deC F α)
  · rw [← this]
    show R h = R (h / deC F α * deC F α)
    rw [div_mul_cancel₀ _ hc]
  · refine dlog_resF_eq_zero_of_isRegularAt (placeInInvertedCoord α Q) ((regular_iff (placeInInvertedCoord α Q) (toInvertedCoordField₂ α (f * deC F α))).2 ?_)
    rw [ordw_placeInInvertedCoord, mul_div_cancel_right₀ _ hc]
    exact (regular_iff Q f).1 hf
  · show R (dx k F g * deC F α) = 0
    rw [mul_comm, ← e2]
    exact resF_dx_eq_zero (placeInInvertedCoord α Q) (toInvertedCoordField₂ α g)
  · show R (dx k F t / t * deC F α) = 1
    rw [div_mul_eq_mul_div, mul_comm, ← e2]
    exact placeResidue_dlog_unif_eq_one (placeInInvertedCoord α Q) (t := toInvertedCoordField₂ α t) ht

theorem not_liesOverInfty_of_placeInInvertedCoord₂ (Q : Place k F) (h : LiesOverInfty (placeInInvertedCoord α Q)) : ¬ LiesOverInfty Q := by
  intro h'
  have h1 : 1 < Q.1.valuation (algebraMap (RatFunc k) F RatFunc.X - algebraMap k F α)⁻¹ := by
    rw [← algebraMap_invertedCoordField_X₂]; exact h
  have h2 : Q.1.valuation (algebraMap k F α) ≤ 1 := (Q.1.valuation_le_one_iff _).2 (Q.2.1 α)
  have h3 : 1 < Q.1.valuation (algebraMap (RatFunc k) F RatFunc.X) := h'
  rw [map_inv₀, Valuation.map_sub_eq_of_lt_left _ (h2.trans_lt h3)] at h1
  exact absurd (inv_lt_one_of_one_lt₀ h3) h1.not_gt
end

def logDerivModFiniteDimAtPlaces (k : Type) [NormedField k] [CharZero k] [IsAlgClosed k] (M : Type) [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] (I : Place k M → Prop) : Prop :=
  ∀ S : Finset (Place k M), ∃ (W : Submodule k M) (ξ : M → M), FiniteDimensional k W ∧
    (∀ h ∈ W, ∀ Q : Place k M, ¬ I Q → -1 ≤ formOrder₂ Q h ∧ (Q ∉ S → 0 ≤ formOrder₂ Q h)) ∧
    (∀ f : M, f ≠ 0 → ξ f ∈ W ∧ ∀ b ∈ S, ¬ I b → placeResidue b (ξ f) = (ord b f : k)) ∧
    ∀ (CC : Type) [NormedField CC] [IsUltrametricDist CC] (φ : M →+* CC), (∀ c : k, ‖φ (algebraMap k M c)‖ = ‖c‖) →
      (∃ δ : ℝ, 0 < δ ∧ ∀ c : k, δ ≤ ‖φ (algebraMap (RatFunc k) M RatFunc.X) - φ (algebraMap k M c)‖) →
      (∃ δ : ℝ, 0 < δ ∧ ∀ c : k, δ ≤ ‖φ (algebraMap (RatFunc k) M RatFunc.X - algebraMap k M 0)⁻¹ - φ (algebraMap k M c)‖) →
      ∃ C : ℝ, ∀ (f : M) (ε : ℝ), f ≠ 0 → 0 ≤ ε → (∀ Q ∉ S, ‖(ord Q f : k)‖ ≤ ε) →
        ‖φ (dx k M f / f - ξ f)‖ ≤ C * ε

variable {k : Type} [NormedField k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [Algebra k F] [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F]

theorem logDerivModFiniteDimAtPlaces_liesOverInfty₂ : logDerivModFiniteDimAtPlaces k F fun Q => LiesOverInfty Q := by
  intro S
  obtain ⟨W, ξ, h1, h2, h3, h4⟩ := AbsoluteGrothendieck.CrossedProductTowers.LogarithmicDerivatives.core (k := k) (M := F) S
  refine ⟨W, ξ, h1, h2, h3, fun CC _ _ φ a b _ => ?_⟩
  obtain ⟨C, hC⟩ := h4 CC φ a b
  exact ⟨C, fun f ε e1 e2 e3 => hC f ε e1 e2 fun Q hQ _ => e3 Q hQ⟩

theorem logDerivModFiniteDimAtPlaces_placeInInvertedCoord_zero : logDerivModFiniteDimAtPlaces k F fun Q => LiesOverInfty (placeInInvertedCoord (0 : k) Q) := by
  intro S
  have hh : AbsoluteGrothendieck.CrossedProductTowers.LogarithmicDerivatives.Core k (invertedCoordField F (0 : k)) := AbsoluteGrothendieck.CrossedProductTowers.LogarithmicDerivatives.core
  obtain ⟨W0, ξ0, h1, h2, h3, h4⟩ := hh S
  let W : Submodule k F := W0
  let ξ : F → F := ξ0
  have : FiniteDimensional k W := h1
  have hc := deC_ne_zero₂ (F := F) (0 : k)
  refine ⟨W.map (LinearMap.mulRight k (deC F (0 : k))⁻¹), fun f => ξ f / deC F (0 : k), inferInstance, ?_,
    fun f hf => ⟨⟨ξ f, (h3 f hf).1, (div_eq_mul_inv _ _).symm⟩, fun b hb hI => ?_⟩, fun CC _ _ φ a _ b => ?_⟩
  · rintro _ ⟨h, hh, rfl⟩ Q hQ
    have : -1 ≤ formOrder₂ (placeInInvertedCoord (0 : k) Q) (toInvertedCoordField₂ 0 h) ∧ (Q ∉ S → 0 ≤ formOrder₂ (placeInInvertedCoord (0 : k) Q) (toInvertedCoordField₂ 0 h)) := h2 h hh Q hQ
    rw [ordw_placeInInvertedCoord, div_eq_mul_inv] at this
    exact this
  · refine (resF_placeInInvertedCoord 0 b (ξ f)).symm.trans ?_; exact (h3 f hf).2 b hb hI
  · obtain ⟨C, hC⟩ := h4 CC φ a (by rw [← algebraMap_invertedCoordField_X₂] at b; exact b)
    refine ⟨C * ‖φ (deC F (0 : k))⁻¹‖, fun f ε e1 e2 e3 => ?_⟩
    have e4 : ‖φ (invertedCoordDerivation F (0 : k) f / f - ξ f)‖ ≤ C * ε :=
      hC f ε e1 e2 fun Q hQ _ => e3 Q hQ
    have e5 : invertedCoordDerivation F (0 : k) f = deC F (0 : k) * dx k F f := dx_invertedCoordField_eq 0 f
    rw [e5] at e4
    have e6 : dx k F f / f - ξ f / deC F (0 : k) = (deC F (0 : k) * dx k F f / f - ξ f) * (deC F (0 : k))⁻¹ := by
      field_simp
    rw [e6, map_mul, norm_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right e4 (norm_nonneg _)

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.R.LogarithmicForms
