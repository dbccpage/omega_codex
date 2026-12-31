import Gln.Functoriality.SmallRank.RealGroups.Capelli.Determinant
import Gln.Functoriality.SmallRank.RealGroups.Capelli.DifferentialOperators
open Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace IsobaricSumTheory.CapC1
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc RamanujanSelberg RamanujanSelberg.CapelliOperatorCalculus
open SymplecticTransfer (rt)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem mul_capelliDet_comm {A : Type} [Ring A] [Algebra ℂ A] {E : Fin n → Fin n → A} (hE : UnitaryBaseChange.ChevalleyEilenbergAlgebra.SatisfiesGLCommutationRelations E) (u : ℂ) (c d : Fin n) :
    E c d * capelliColumnDet E u = capelliColumnDet E u * E c d := by
  obtain ⟨e, ι, h0⟩ := UnitaryBaseChange.ChevalleyEilenbergAlgebra.exists_exterior_interior_matrices (σ := Fin n) (A := A)
  let s0 := u + ((n : ℂ) - 1) / 2
  obtain ⟨C, hC⟩ := h0.exC hE (x := algebraMap ℂ A (-s0)) (fun y => Algebra.commutes _ y) 0
  have b := CapelliMultilinearExpansion.Md_sum_smul_Fm_eq_det_neg_smul h0 CapelliMultilinearExpansion.scal_hom hE s0 hC 1
  have c1 : (fun k a => ∑ d, (1 : Matrix (Fin n) (Fin n) ℂ) k d • CapelliMultilinearExpansion.ShiftedColumnEntry E s0 k a d) =
      fun k a => CapelliMultilinearExpansion.ShiftedColumnEntry E s0 k a k := by
    funext k a; simp [Matrix.one_apply, ite_smul]
  rw [c1] at b
  have z := h0.central hE (fun y => Algebra.commutes _ y) hC c d
  rw [CapelliMultilinearExpansion.capelliColumnDet_eq_orderedColumnDet, b, mul_smul_comm, smul_mul_assoc, z]
theorem columnDet_intertwine {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (L : V →ₗ[ℂ] W)
    (E : Fin n → Fin n → Module.End ℂ V) (E' : Fin n → Fin n → Module.End ℂ W) (h : ∀ a b v, L (E a b v) = E' a b (L v))
    (u : ℂ) (v : V) : L (capelliColumnDet E u v) = capelliColumnDet E' u (L v) := by
  simp only [RamanujanSelberg.capelliColumnDet, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_zsmul]
  refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
  induction List.finRange n with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ← ih, LinearMap.add_apply, map_add, h]
    split_ifs <;> simp [Module.algebraMap_end_apply]
theorem capelli_rightTranslate₂ {f : GLFin n 𝕜 → ℂ} (hf : SmoothG f) (κ : GLFin n 𝕜) (u : ℂ) (g : GLFin n 𝕜) :
    capelli (.id _) u (rt κ f) g = capelli (.id _) u f (g * κ) := by
  obtain ⟨W, E, θ, hW, hE, elementaryMatrixOperator_gl_relations, hc, hrt, hcomm⟩ := capCalc 𝕜 n
  let R : W →ₗ[ℂ] W := { toFun := fun v => ⟨rt κ v.1, hrt κ v.1 v.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let E' : Fin n → Fin n → Module.End ℂ W := fun a b => ∑ c, ∑ d, (θ (κ.val c a) * θ (κ⁻¹.val b d)) • E c d
  have hR : ∀ a b v, R (E a b v) = E' a b (R v) := fun a b v => Subtype.ext (by
    show rt κ (E a b v).1 = _
    rw [hE, hcomm κ a b v.1 v.2]
    have e0 : E' a b (R v) = ∑ c, ∑ d, (θ (κ.val c a) * θ (κ⁻¹.val b d)) • E c d (R v) := by
      simp only [E', LinearMap.sum_apply, LinearMap.smul_apply]
    rw [e0]
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, hE]
    rfl)
  let fW : W := ⟨f, (hW f).2 hf⟩
  have e1 := columnDet_intertwine R E E' hR u fW
  have e2 := (capAlg n (Module.End ℂ W) E u elementaryMatrixOperator_gl_relations).2 (GeneralLinearGroup.map θ κ)
  have e3 : (fun a b => ∑ c, ∑ d, ((GeneralLinearGroup.map θ κ).val c a * (GeneralLinearGroup.map θ κ)⁻¹.val b d) • E c d) = E' := by
    funext a b; simp [E', ← map_inv]
  rw [e3] at e2
  rw [e2] at e1
  have := congrArg (fun v : W => v.1 g) e1
  rw [hc] at this
  refine this.symm.trans ?_
  show rt κ (capelliColumnDet E u fW).1 g = _
  rw [hc]; rfl
theorem commutator_smul_sub_I_smul {A : Type} [Ring A] [Algebra ℂ A] (a b b' c c' : A) (x : ℂ) (h1 : a * b - b * a = c)
    (h2 : a * b' - b' * a = c') :
    a * (x • (b - Complex.I • b')) - (x • (b - Complex.I • b')) * a = x • (c - Complex.I • c') := by
  rw [← h1, ← h2]
  simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub]
  module
theorem Rt_commutator_Q (X Y : SquareMatrix₇ n 𝕜) : RightLieDerivative X * Q Y - Q Y * RightLieDerivative X = Q (X * Y - Y * X) := by
  simp only [Q_ap]
  refine commutator_smul_sub_I_smul (A := SmoothFunctionEnd 𝕜 n) _ _ _ _ _ _ (Rt_commutator _ _) ?_
  rw [Rt_commutator, smul_mul_assoc, mul_smul_comm, ← smul_sub]
theorem Q_cen (X : SquareMatrix₇ n 𝕜) (u : ℂ) : Commute (Q X) (capelliColumnDet (ElementaryMatrixOperator : Fin n → Fin n → SmoothFunctionEnd 𝕜 n) u) := by
  have e : X = ∑ c, ∑ d, X c d • single c d (1 : 𝕜) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    simp only [smul_single, smul_eq_mul, mul_one]
  rw [e]
  simp only [map_sum, Q_th]
  exact Commute.sum_left _ _ _ fun c _ => Commute.sum_left _ _ _ fun d _ =>
    Commute.smul_left (mul_capelliDet_comm elementaryMatrixOperator_gl_relations u c d) _
theorem sub_aux {A : Type} [Ring A] {a b c : A} (h : a * c - c * a = b * c - c * b) : (a - b) * c = c * (a - b) := by
  rw [sub_mul, mul_sub]
  linear_combination (norm := noncomm_ring) h
theorem Rt_capelliDet_comm (X : SquareMatrix₇ n 𝕜) (u : ℂ) (f : Sm 𝕜 n) :
    RightLieDerivative X (capelliColumnDet (ElementaryMatrixOperator : Fin n → Fin n → SmoothFunctionEnd 𝕜 n) u f) = capelliColumnDet (ElementaryMatrixOperator : Fin n → Fin n → SmoothFunctionEnd 𝕜 n) u (RightLieDerivative X f) := by
  have h1 : ∀ a b, ((RightLieDerivative X - Q X : SmoothFunctionEnd 𝕜 n)) * ElementaryMatrixOperator a b = ElementaryMatrixOperator a b * (RightLieDerivative X - Q X) := fun a b =>
    sub_aux (A := SmoothFunctionEnd 𝕜 n) ((Rt_commutator_Q X _).trans (lieOperator_commutator X _).symm)
  have h2 := columnDet_intertwine (RightLieDerivative X - Q X : SmoothFunctionEnd 𝕜 n) ElementaryMatrixOperator ElementaryMatrixOperator (fun a b v => LinearMap.congr_fun (h1 a b) v) u f
  have h3 := LinearMap.congr_fun (Q_cen X u).eq f
  simp only [Module.End.mul_apply] at h3
  simp only [LinearMap.sub_apply, map_sub, h3] at h2
  exact sub_left_injective h2
theorem cap_lie {f : GLFin n 𝕜 → ℂ} (hf : SmoothG f) (X : SquareMatrix₇ n 𝕜) (u : ℂ) :
    capelli (.id _) u (lieDerivativeAlong (.id _) X f) = lieDerivativeAlong (.id _) X (capelli (.id _) u f) := by
  have h := congrArg Subtype.val (Rt_capelliDet_comm X u ⟨f, hf⟩)
  rw [capelliColumnDet_elementaryMatrixOperator_val] at h
  refine h.symm.trans ?_
  show lieDerivativeAlong (.id _) X (capelliColumnDet (ElementaryMatrixOperator : Fin n → Fin n → SmoothFunctionEnd 𝕜 n) u ⟨f, hf⟩).1 = _
  rw [capelliColumnDet_elementaryMatrixOperator_val]
section gen
variable {H : Type} [Group H] (j : GLFin n 𝕜 →* H)
theorem cap_sub {H' : Type} [Group H'] (j' : GLFin n 𝕜 →* H') (p : H' → H) (hp : ∀ g y, p (g * j' y) = p g * j y)
    (u : ℂ) (φ : H → ℂ) (g : H') : capelli j' u (fun x => φ (p x)) g = capelli j u φ (p g) := by
  have l : ∀ X (f : H → ℂ) x, lie j' X (fun x => f (p x)) x = lie j X f (p x) := fun X f x => by
    simp only [lie, hp]
  simp only [capelli]
  refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
  induction List.finRange n generalizing g with
  | nil => rfl
  | cons b l' ih =>
    simp only [List.foldr_cons]
    rw [ih g, funext ih]
    simp only [elementaryLieDerivative, l]
theorem cap_res (u : ℂ) (φ : H → ℂ) (g : H) (y : GLFin n 𝕜) :
    capelli (.id _) u (fun h => φ (g * j h)) y = capelli j u φ (g * j y) :=
  cap_sub j (.id _) (fun h => g * j h) (fun a b => by simp [mul_assoc]) u φ y
theorem cap_far (x : H) (hx : ∀ y, j y * x = x * j y) (u : ℂ) (φ : H → ℂ) :
    capelli j u (rt x φ) = rt x (capelli j u φ) := funext fun g =>
  cap_sub j j (fun h => h * x) (fun a b => by simp [mul_assoc, hx]) u φ g
theorem cap_near (h : GLFin n 𝕜) (u : ℂ) (φ : H → ℂ) (hs : ∀ g, SmoothG fun y => φ (g * j y)) :
    capelli j u (rt (j h) φ) = rt (j h) (capelli j u φ) := funext fun g => by
  have a := cap_res j u (rt (j h) φ) g 1
  have b := capelli_rightTranslate₂ (hs g) h u 1
  rw [map_one, mul_one] at a
  rw [one_mul, cap_res] at b
  rw [← a]
  refine Eq.trans ?_ b
  congr 1
  funext y
  simp [SymplecticTransfer.rt, mul_assoc]
theorem capelli_lieDeriv_comm (X : SquareMatrix₇ n 𝕜) (u : ℂ) (φ : H → ℂ) (hs : ∀ g, SmoothG fun y => φ (g * j y)) :
    capelli j u (lieDerivativeAlong j X φ) = lieDerivativeAlong j X (capelli j u φ) := funext fun g => by
  have a := cap_res j u (lieDerivativeAlong j X φ) g 1
  have b := congrFun (cap_lie (hs g) X u) 1
  rw [map_one, mul_one] at a
  rw [← a]
  have e : (fun h => lieDerivativeAlong j X φ (g * j h)) = lieDerivativeAlong (.id _) X fun y => φ (g * j y) := by
    funext h; simp [lieDerivativeAlong, mul_assoc]
  rw [e, b]
  simp only [lieDerivativeAlong, cap_res, one_mul, MonoidHom.id_apply]
end gen
end IsobaricSumTheory.CapC1
end
