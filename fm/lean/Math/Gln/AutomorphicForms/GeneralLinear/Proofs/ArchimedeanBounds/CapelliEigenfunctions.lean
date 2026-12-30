import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanBounds.HaarMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LocalParameter.CapelliTransposeInverse
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliOperator.ColumnDeterminantProduct

open Filter Complex RamanujanSelberg Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanCapelliKernels
open GeneralLinearForms.RankinSelbergDefinitions hiding IsSmoothVector₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.FirstRowExpansion GeneralLinearForms.Proofs₂.RealCapelliEigenvalues GeneralLinearForms.Proofs₂.ArchimedeanBounds_res GeneralLinearForms.Proofs₂.CapelliProducts GeneralLinearForms.Proofs₂.ArchimedeanHaarMeasure

variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}

theorem columnDet_transpose_of_commute {R : Type} [Ring R] (d : Fin n → Fin n → R) (h : ∀ i j k l, d i j * d k l = d k l * d i j) : ArchimedeanModels.columnDeterminant (fun a b => d b a) = ArchimedeanModels.columnDeterminant d := by
  have hs : ∀ x ∈ {x | ∃ i j, x = d i j}, ∀ y ∈ {x | ∃ i j, x = d i j}, x * y = y * x := by
    rintro x ⟨i, j, rfl⟩ y ⟨k, l, rfl⟩; exact h _ _ _ _
  have := Subring.isMulCommutative_closure (fun x hx y hy _ => hs x hx y hy)
  let D : Matrix (Fin n) (Fin n) (Subring.closure {x | ∃ i j, x = d i j}) := fun i j => ⟨d i j, Subring.subset_closure ⟨i, j, rfl⟩⟩
  have h1 := CapelliTranslationInvariance.coe_det_eq_columnDet _ D
  have h2 := CapelliTranslationInvariance.coe_det_eq_columnDet _ Dᵀ
  open scoped IsMulCommutative in rw [Matrix.det_transpose] at h2
  exact h2.symm.trans h1

def tp (g : GL (Fin n) 𝕜) : GL (Fin n) 𝕜 := transposeInverse₃ g⁻¹
def Tm (n : ℕ) (𝕜 : Type) [RCLike 𝕜] : Mx n 𝕜 ≃L[ℝ] Mx n 𝕜 := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun x a b => x b a, invFun := fun x a b => x b a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
    left_inv := fun _ => rfl, right_inv := fun _ => rfl }
theorem vl_tp_eq_Tm_vl (g : GL (Fin n) 𝕜) : vl (tp g) = Tm n 𝕜 (vl g) := rfl
theorem dt_tp_eq_dt (g : GL (Fin n) 𝕜) : dt (tp g) = dt g := Units.ext (Matrix.det_transpose g.val)

theorem pd_comp_tp (k b : Fin n) (H : GL (Fin n) 𝕜 → ℂ) : ArchimedeanModels.pd k b (fun x => H (tp x)) = fun x => ArchimedeanModels.pd b k H (tp x) := by
  funext g
  have e : ∀ c : 𝕜, Tm n 𝕜 (ArchimedeanModels.singleTerm₂ k b c) = ArchimedeanModels.singleTerm₂ b k c := fun c => by
    funext i j
    change ArchimedeanModels.singleTerm₂ k b c j i = _
    simp only [singleEntry_apply, and_comm]
  rw [partialDeriv_eq_entryDeriv_extendZero, partialDeriv_eq_entryDeriv_extendZero, P_congr (extendZero_eq_of_forall_eq (Ψ := ex0 H ∘ Tm n 𝕜) fun g => (extendZero_apply_toMatrix H (tp g)).symm) k b (mem_U g), P, P, D, D, D, D,
    (Tm n 𝕜).comp_right_fderiv, vl_tp_eq_Tm_vl, ← e, ← e]
  rfl

theorem pdet_comp_tp {H : GL (Fin n) 𝕜 → ℂ} (hH : Sm H) (g : GL (Fin n) 𝕜) : ArchimedeanModels.partialDerivDet (fun x => H (tp x)) g = ArchimedeanModels.partialDerivDet H (tp g) := by
  have hp := MatrixDerivatives.main
  rw [← CapelliDeterminantFormula.columnDet_partialDeriv_apply hp ⟨H, hH⟩, ← columnDet_transpose_of_commute _ (CapelliDeterminantFormula.weylOperator₃ hp).2.1, CapelliDeterminantFormula.columnDet_apply_eq_sum_perm, ArchimedeanModels.partialDerivDet]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [CapelliDeterminantFormula.foldr_val hp _ (fun b h => ArchimedeanModels.pd b (σ b) h) (fun _ _ => rfl)]
  congr 1
  revert g
  generalize List.finRange n = l
  induction l with
  | nil => exact fun _ => rfl
  | cons b l ih => intro g; rw [List.foldr_cons, List.foldr_cons, funext ih, pd_comp_tp]

theorem sm_comp_tinv {F : GL (Fin n) 𝕜 → ℂ} (h : Sm F) : Sm fun y => F (transposeInverse₃ y) := ParameterListDuality.smoothAt_comp_theta (J 𝕜 n) transposeInverse₃ ParameterListDuality.transpose_inv_mul (fun _ => rfl) F h

theorem capelli_comp_transpose (hA : ArchimedeanModels.TwistedCapelliIdentityOnGroup) (hc : ArchimedeanModels.DetCharacterShiftsDiagonalOperators) {F : GL (Fin n) 𝕜 → ℂ} (h : Sm F) (u : ℂ) (g : GL (Fin n) 𝕜) :
    capelli (J 𝕜 n) u (fun x => F (tp x)) g = capelli (J 𝕜 n) u F (tp g) := by
  set e : CharacterEntry := (0, u - ((n : ℂ) - 1) / 2) with he
  have hu : rA 𝕜 e + ((n : ℂ) - 1) / 2 = u := by simp [rA, he]
  have h1 := hA 𝕜 n (fun x => F (tp x)) e g (smooth_comp_inv₂ (sm_comp_tinv h))
  have h2 := hA 𝕜 n F e (tp g) h
  have h3 := pdet_comp_tp (smooth_mul₂ (hc 𝕜 n e).1 h) g
  simp only [dt_tp_eq_dt] at h2 h3
  rw [hu] at h1 h2
  rw [h3, show g.val.det = (tp g).val.det from (Matrix.det_transpose g.val).symm, ← h2] at h1
  exact mul_right_cancel₀ (ArchimedeanCharacterProperties.quasiChar_ne_zero RealOrComplexCharacters.main _ _) h1

theorem cap_inv (hA : ArchimedeanModels.TwistedCapelliIdentityOnGroup) (hc : ArchimedeanModels.DetCharacterShiftsDiagonalOperators) (hR : ArchimedeanModels.CapelliOperatorRowDeterminant) {F : GL (Fin n) 𝕜 → ℂ} (h : Sm F) (u : ℂ) (g : GL (Fin n) 𝕜) :
    capelli (J 𝕜 n) u (fun x => F x⁻¹) g = (-1) ^ n * capelli (J 𝕜 n) (-u) F g⁻¹ := by
  have e : ∀ x : GL (Fin n) 𝕜, transposeInverse₃ (tp x) = x⁻¹ := fun x => ParameterListDuality.transpose_inv_transpose_inv _
  have := capelli_comp_transpose hA hc (sm_comp_tinv h) u g
  simp only [e] at this
  rw [this, ParameterListDuality.cap_t hR F h, e]

theorem cap_tw (hc : ArchimedeanModels.DetCharacterShiftsDiagonalOperators) (x : CharacterEntry) {F : GL (Fin n) 𝕜 → ℂ} (h : Sm F) (u : ℂ) (g : GL (Fin n) 𝕜) :
    capelli (J 𝕜 n) u (fun y => ch x (dt y) * F y) g = ch x (dt g) * capelli (J 𝕜 n) (u + rA 𝕜 x) F g := by
  let ρ : V 𝕜 n →ₗ[ℂ] GL (Fin n) 𝕜 → ℂ :=
    { toFun := fun f y => ch x (dt y) * f.1 y, map_add' := fun _ _ => funext fun _ => mul_add _ _ _, map_smul' := fun _ _ => funext fun _ => mul_left_comm _ _ _ }
  have h1 := map_cdet_eq_capelli (fun a b => ElementaryMatrixOperator₃ a b + if a = b then algebraMap ℂ _ (rA 𝕜 x) else 0) ρ (fun a b f => funext fun y => by
    refine Eq.trans ?_ ((hc 𝕜 n x).2 f.1 f.2 a b y).symm
    rw [← Ev_val]
    split_ifs <;> rfl) u ⟨F, h⟩
  have h2 : capelliDeterminant (fun a b : Fin n => (ElementaryMatrixOperator₃ a b : Module.End ℂ (V 𝕜 n)) + if a = b then algebraMap ℂ _ (rA 𝕜 x) else 0) u = capelliDeterminant ElementaryMatrixOperator₃ (u + rA 𝕜 x) := by
    unfold capelliDeterminant
    refine Finset.sum_congr rfl fun σ _ => congrArg _ (congrArg _ (List.map_congr_left fun b _ => ?_))
    beta_reduce
    split_ifs
    · rw [add_assoc, ← map_add]; congr 2; ring
    · rw [add_zero]
  rw [h2] at h1
  rw [← cap_val _ ⟨F, h⟩]
  exact (congrFun h1 g).symm

theorem caps_eig {f : GL (Fin n) 𝕜 → ℂ} (hf : Sm f) (c : ℂ → ℂ) (h : ∀ a g, capelli (J 𝕜 n) a f g = c a * f g) (u : List ℂ) :
    caps u f = fun g => (u.map c).prod * f g := by
  induction u with
  | nil => funext g; simp [caps]
  | cons a u ih =>
    funext g
    change capelli _ a (caps u f) g = _
    have := congrFun (cap_val a ((u.map c).prod • (⟨f, hf⟩ : V 𝕜 n))) g
    rw [map_smul, Submodule.coe_smul, cap_val, Pi.smul_apply, h] at this
    rw [ih, List.map_cons, List.prod_cons]
    exact this.symm.trans (by rw [smul_eq_mul]; ring)

end GeneralLinearForms.Proofs₂.ArchimedeanCapelliKernels
