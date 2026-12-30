import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliOperator
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliOperator.DeterminantFormula
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliOperator.ColumnDeterminantProduct
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliOperator.PartialDerivatives

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.CapelliTranslationInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.CapelliDeterminantFormula

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable (hp : PartialDerivativeRulesOnGroup)

def Tr (a : ℂ) (y : GL (Fin n) 𝕜) : AddMonoid.End (SS hp 𝕜 n) :=
  AddMonoidHom.mk' (fun f => ⟨fun z => a * f.1 (z * y), smoothGL_const_mul_translate a y f.2⟩)
    (fun f f' => Subtype.ext (funext fun g => mul_add _ _ _))

abbrev ConstantMultiplication (c : ℂ) : AddMonoid.End (SS hp 𝕜 n) := MultiplicationOperator hp (fun _ => c) (smoothGL_const c)

theorem sum_val {ι : Type} (s : Finset ι) (A : ι → AddMonoid.End (SS hp 𝕜 n)) (f : SS hp 𝕜 n) (g : GL (Fin n) 𝕜) :
    ((∑ c ∈ s, A c) f).1 g = ∑ c ∈ s, (A c f).1 g := by
  rw [← ev_apply, map_sum]; rfl

theorem columnDet_const_apply (M : Matrix (Fin n) (Fin n) 𝕜) (h : SS hp 𝕜 n) (g : GL (Fin n) 𝕜) :
    (columnDeterminant (fun i j => ConstantMultiplication hp (cc (M i j))) h).1 g = cc M.det * h.1 g := by
  rw [columnDet_apply_eq_sum_perm, cc_det, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [foldr_val hp _ (fun b h g => cc (M (σ b) b) * h g) (fun _ _ => rfl),
    foldr_mul (fun b _ => cc (M (σ b) b)), mul_assoc]

include hp in
theorem pdet_const_mul_comp_mul_right (a : ℂ) (y : GL (Fin n) 𝕜) {f : GL (Fin n) 𝕜 → ℂ} (hf : CapelliDeterminantFormula.Sm f) (x : GL (Fin n) 𝕜) :
    partialDerivDet (fun z => a * f (z * y)) x = a * (cc y.val.det * partialDerivDet f (x * y)) := by
  have h1 := columnDet_mul_eq_mul_columnDet (PartialDerivativeEnd hp (𝕜 := 𝕜) (n := n)) (fun k b => ∑ c, ConstantMultiplication hp (cc (y.val b c)) * PartialDerivativeEnd hp k c) (Tr hp a y) (fun k b => by
    refine AddMonoidHom.ext fun f => Subtype.ext (funext fun g => ?_)
    show pd k b (fun z => a * f.1 (z * y)) g = a * ((∑ c, ConstantMultiplication hp (cc (y.val b c)) * PartialDerivativeEnd hp k c : AddMonoid.End (SS hp 𝕜 n)) f).1 (g * y)
    rw [partialDerivGL_const_mul_translate a y f.2, sum_val]; rfl)
  rw [columnDet_sum_mul (PartialDerivativeEnd hp) (fun b c => ConstantMultiplication hp (cc (y.val b c))) (weylOperator₃ hp).2.1
    (fun i j k l => AddMonoidHom.ext fun f => Subtype.ext (funext fun g => mul_left_comm _ _ _))
    (fun i j k l => AddMonoidHom.ext fun f => Subtype.ext (funext fun g => partialDerivGL_const_mul _ f.2 i j g))] at h1
  have h2 := congrArg (fun A : AddMonoid.End (SS hp 𝕜 n) => (A ⟨f, hf⟩).1 x) h1
  have h3 : (columnDeterminant (PartialDerivativeEnd hp) (Tr hp a y ⟨f, hf⟩)).1 x =
      a * (columnDeterminant (fun b c => ConstantMultiplication hp (cc (y.val b c))) (columnDeterminant (PartialDerivativeEnd hp) ⟨f, hf⟩)).1 (x * y) := h2
  rw [columnDet_partialDeriv_apply, columnDet_const_apply, columnDet_partialDeriv_apply] at h3
  exact h3

theorem main : PartialDerivativeRulesOnGroup → DetCharacterShiftsDiagonalOperators → TwistedCapelliIdentityOnGroup → CapelliCommutesWithRightTranslation := by
  intro hp hc hA 𝕜 _ n f u x y hf
  have rc := RealOrComplexCharacters.main
  set e : CharacterEntry := (0, u - ((n : ℂ) - 1) / 2) with he
  have hu : rA 𝕜 e + ((n : ℂ) - 1) / 2 = u := by simp [rA, he]
  have h1 := hA 𝕜 n (fun z => f (z * y)) e x (by simpa using smoothGL_const_mul_translate 1 y hf)
  have h2 := hA 𝕜 n f e (x * y) hf
  rw [hu] at h1 h2
  have hy := ArchimedeanCharacterProperties.quasiChar_ne_zero rc e (dt y)
  have hx := ArchimedeanCharacterProperties.quasiChar_ne_zero rc e (dt x)
  have h3 : (fun z : GL (Fin n) 𝕜 => ch e (dt z) * f (z * y)) =
      fun z => (ch e (dt y))⁻¹ * (fun w => ch e (dt w) * f w) (z * y) := by
    funext z
    have : dt (z * y) = dt z * dt y := map_mul _ _ _
    simp only [this, ArchimedeanCharacterProperties.quasiChar_apply_mul rc]
    field_simp
  rw [h3, pdet_const_mul_comp_mul_right hp _ y (smoothGL_mul hp (hc 𝕜 n e).1 hf)] at h1
  have h4 : cc (x * y).val.det = cc x.val.det * cc y.val.det := by
    rw [Units.val_mul, Matrix.det_mul]; exact ((rc 𝕜).1 _ _).2.1
  have h5 : dt (x * y) = dt x * dt y := map_mul _ _ _
  rw [h4, h5, ArchimedeanCharacterProperties.quasiChar_apply_mul rc] at h2
  apply mul_right_cancel₀ hx
  rw [h1]
  apply mul_right_cancel₀ hy
  rw [mul_assoc (capelli _ _ _ _), h2]
  field_simp

end GeneralLinearForms.Proofs₂.CapelliTranslationInvariance
