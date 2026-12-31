import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.EnvelopingIdentity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.TestFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InfinitesimalCharacter.InducedRepresentation

open Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.CapelliProducts
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.FirstRowExpansion GeneralLinearForms.Proofs₂.RealCapelliEigenvalues GeneralLinearForms.Proofs₂.ArchimedeanBounds_res

variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}

theorem tyN_lie {χ : 𝕜 → ℂ} {f : GL (Fin n) 𝕜 → ℂ} (h : TyN χ f) (X : Matrix (Fin n) (Fin n) 𝕜) : TyN χ (lie (J 𝕜 n) X f) := by
  intro y g hy
  unfold lie
  simp only [MonoidHom.id_apply]
  rw [← deriv_const_mul_field]
  congr 1; funext s
  rw [mul_assoc, h _ _ hy]

theorem tyN_dE {χ : 𝕜 → ℂ} {f : GL (Fin n) 𝕜 → ℂ} (h : TyN χ f) (a b : Fin n) : TyN χ (elementaryLieDerivative (J 𝕜 n) a b f) := by
  intro y g hy
  unfold elementaryLieDerivative
  rw [tyN_lie h _ y g hy, tyN_lie h _ y g hy]; ring

theorem tyN_capelli {χ : 𝕜 → ℂ} {f : GL (Fin n) 𝕜 → ℂ} (h : TyN χ f) (u : ℂ) : TyN χ (capelli (J 𝕜 n) u f) := by
  intro y g hy
  unfold capelli
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_left_comm]
  congr 1
  revert y g
  change TyN χ _
  generalize List.finRange n = l
  induction l with
  | nil => exact h
  | cons b l ih =>
    intro y g hy
    simp only [List.foldr_cons]
    rw [tyN_dE ih _ _ y g hy, ih y g hy]
    split_ifs <;> ring

theorem sm_capelli {f : GL (Fin n) 𝕜 → ℂ} (h : Sm f) (u : ℂ) : Sm (capelli (J 𝕜 n) u f) := by
  rw [← cap_val u ⟨f, h⟩]; exact (capelliDeterminant ElementaryMatrixOperator₃ u ⟨f, h⟩).2

theorem sm_caps_of_sm {f : GL (Fin n) 𝕜 → ℂ} (h : Sm f) (u : List ℂ) : Sm (caps u f) := by
  induction u with
  | nil => exact h
  | cons a u ih => exact sm_capelli ih a

theorem caps_lt (u : List ℂ) (f : GL (Fin n) 𝕜 → ℂ) (y : GL (Fin n) 𝕜) : caps u (fun z => f (y * z)) = fun x => caps u f (y * x) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    funext x
    change capelli _ a (caps u _) x = _
    rw [ih]; exact (InfinitesimalCharacterTransport.cap_tr (J 𝕜 n) a _ y x).symm

theorem capelliProduct_rightTranslate (hK : ArchimedeanModels.CapelliCommutesWithRightTranslation) (u : List ℂ) {f : GL (Fin n) 𝕜 → ℂ} (h : Sm f) (y : GL (Fin n) 𝕜) : caps u (fun z => f (z * y)) = fun x => caps u f (x * y) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    funext x
    change capelli _ a (caps u _) x = _
    rw [ih]; exact hK 𝕜 n _ a x y (sm_caps_of_sm h u)

theorem main : ArchimedeanModels.CapelliCommutesWithRightTranslation → ArchimedeanBounds.CapelliOperatorSmoothEquivariant := by
  intro hK 𝕜 _ n u f hf
  refine ⟨continuous_of_smoothGL hf, sm_caps_of_sm hf u, fun h => ?_, fun x y => ⟨congrFun (capelliProduct_rightTranslate hK u hf y) x, congrFun (caps_lt u f y) x⟩⟩
  induction u with
  | nil => exact h
  | cons a u ih => exact tyN_capelli ih a

end GeneralLinearForms.Proofs₂.CapelliProducts
