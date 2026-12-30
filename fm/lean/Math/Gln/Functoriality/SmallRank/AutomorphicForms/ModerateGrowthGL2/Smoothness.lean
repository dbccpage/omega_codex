import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Converse
open Matrix Filter Topology
open scoped ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace GT.Bd
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
variable {𝕜 : Type} [RCLike 𝕜]
set_option backward.isDefEq.respectTransparency false in
theorem ex_cont : Continuous (ex : MM 𝕜 → MM 𝕜) := by
  open scoped Matrix.Norms.Operator in
  have : CompleteSpace (M2 𝕜) := FiniteDimensional.complete ℝ _
  have h : Continuous (NormedSpace.exp : M2 𝕜 → M2 𝕜) := NormedSpace.exp_continuous
  exact h
theorem matrixParam_inv_eq_neg (y : MM 𝕜) : (MatrixExpUnit₃ y)⁻¹ = MatrixExpUnit₃ (-y) := by
  rw [← neg_one_smul ℝ y, matrixExpUnit_smul, expG_neg]; rfl
theorem continuous_matrixParam : Continuous (MatrixExpUnit₃ : MM 𝕜 → G2 𝕜) := by
  have h : ∀ a b, Continuous fun y : MM 𝕜 => (MatrixExpUnit₃ y).val a b := fun a b => by
    simp only [ex_val]
    exact (continuous_apply b).comp ((continuous_apply a).comp ex_cont)
  exact SymplecticTransfer.cont_gl h fun a b => by
    simp only [matrixParam_inv_eq_neg]; exact (h a b).comp continuous_neg
structure Fam {V : Type} (C : V → G2 𝕜 → ℂ) (d : M2 𝕜 → V → V) : Prop where
  cont : ∀ v, Continuous (C v)
  der : ∀ v X h, HasDerivAt (fun t : ℝ => C v (h * matrixExpGL X t)) (C (d X v) h) 0
  lin : ∀ v h, ∃ L : M2 𝕜 →ₗ[ℝ] ℂ, ∀ X, C (d X v) h = L X
variable (𝕜) in
abbrev bs := Module.finBasis ℝ (MM 𝕜)
def rc (i : Fin (Module.finrank ℝ (MM 𝕜))) : MM 𝕜 →L[ℝ] ℂ := Complex.ofRealCLM ∘L LinearMap.toContinuousLinearMap ((bs 𝕜).coord i)
theorem rc_ap (i : Fin (Module.finrank ℝ (MM 𝕜))) (Y : MM 𝕜) : rc i Y = (((bs 𝕜).repr Y i : ℝ) : ℂ) := rfl
variable {V : Type} {C : V → G2 𝕜 → ℂ} {d : M2 𝕜 → V → V}
variable (C d) in
def Lv (v : V) (h : G2 𝕜) : MM 𝕜 →L[ℝ] ℂ := ∑ i, C (d (Matrix.of (bs 𝕜 i)) v) h • rc i
theorem rightFrameDifferential_apply (F : Fam C d) (v h) (Y : MM 𝕜) : Lv C d v h Y = C (d (Matrix.of Y) v) h := by
  obtain ⟨L, hL⟩ := F.lin v h
  let A : MM 𝕜 →ₗ[ℝ] ℂ := L ∘ₗ (Matrix.ofLinearEquiv ℝ).toLinearMap
  have e : ∀ Y, C (d (Matrix.of Y) v) h = A Y := fun Y => hL _
  simp only [Lv, e, _root_.sum_apply, _root_.smul_apply, rc_ap, smul_eq_mul]
  conv_rhs => rw [← (bs 𝕜).sum_repr Y]
  simp only [map_sum, map_smul, Complex.real_smul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _
theorem continuous_rightFrameDifferential (F : Fam C d) (v) : Continuous (Lv C d v) :=
  continuous_finsetSum _ fun i _ => (F.cont _).smul continuous_const
theorem hasF0 (F : Fam C d) (v) (g : G2 𝕜) : HasFDerivAt (fun y => C v (g * MatrixExpUnit₃ y)) (Lv C d v g) 0 := by
  have := radial (w := fun y : MM 𝕜 => C v (g * MatrixExpUnit₃ y)) (L := fun y => Lv C d v (g * MatrixExpUnit₃ y)) (fun Y s => ?_)
    ((continuous_rightFrameDifferential F v).comp (continuous_const.mul continuous_matrixParam)).continuousAt
  · simpa [matrixExpUnit_zero] using this
  · simp only [matrixExpUnit_smul, rightFrameDifferential_apply F]
    have h := F.der v (Matrix.of Y) (g * matrixExpGL (Matrix.of Y) s)
    rw [← sub_self s] at h
    refine (h.comp_sub_const s s).congr_of_eventuallyEq (.of_forall fun r => ?_)
    simp only [mul_assoc, ← expG_add, add_sub_cancel]
def GeneralLinearOfEntries (x : MM 𝕜) : G2 𝕜 := if h : (Matrix.of x).det ≠ 0 then .mkOfDetNeZero _ h else 1
theorem Gm_val {x : MM 𝕜} (h : x ∈ InvertibleMatrixSet 𝕜 (Fin 2)) : (GeneralLinearOfEntries x).val = Matrix.of x := by
  rw [GeneralLinearOfEntries, dif_pos (show (Matrix.of x).det ≠ 0 from h)]; rfl
theorem Gm_g (g : G2 𝕜) : GeneralLinearOfEntries g.val = g := Units.ext (Gm_val (ent_mem g))
variable (C) in
def Ph (v : V) (x : MM 𝕜) : ℂ := C v (GeneralLinearOfEntries x)
def rm (y : MM 𝕜) : MM 𝕜 →L[ℝ] MM 𝕜 := LinearMap.toContinuousLinearMap
  { toFun := fun z a b => (Matrix.of z * Matrix.of y) a b
    map_add' := fun z z' => funext₂ fun a b => by
      show ((Matrix.of z + Matrix.of z') * Matrix.of y) a b = _
      rw [Matrix.add_mul]; rfl
    map_smul' := fun c z => funext₂ fun a b => by
      show ((c • Matrix.of z) * Matrix.of y) a b = _
      rw [Matrix.smul_mul]; rfl }
def lm (z : MM 𝕜) : MM 𝕜 →L[ℝ] MM 𝕜 := LinearMap.toContinuousLinearMap
  { toFun := fun y a b => (Matrix.of z * Matrix.of y) a b
    map_add' := fun y y' => funext₂ fun a b => by
      show (Matrix.of z * (Matrix.of y + Matrix.of y')) a b = _
      rw [Matrix.mul_add]; rfl
    map_smul' := fun c y => funext₂ fun a b => by
      show (Matrix.of z * (c • Matrix.of y)) a b = _
      rw [Matrix.mul_smul]; rfl }
theorem rightMul_apply₂ (y z : MM 𝕜) : Matrix.of (rm y z) = Matrix.of z * Matrix.of y := rfl
theorem lm_ap (y z : MM 𝕜) : Matrix.of (lm z y) = Matrix.of z * Matrix.of y := rfl
theorem leftMul_eq_rightMul (y z : MM 𝕜) : lm z y = rm y z := rfl
def InverseInCoordinates (x : MM 𝕜) : MM 𝕜 := fun a b => (Matrix.of x)⁻¹ a b
theorem contDiffOn_inverseInCoordinates : ContDiffOn ℝ ∞ (InverseInCoordinates : MM 𝕜 → MM 𝕜) (InvertibleMatrixSet 𝕜 (Fin 2)) := fun x hx => ContDiffAt.contDiffWithinAt (by
  refine contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_
  simp only [InverseInCoordinates, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine (contDiff_det_matrixOf.contDiffAt.inv hx).mul (contDiff_det_of_entries fun a b => ?_).contDiffAt
  simp only [updateRow_apply, of_apply]; split_ifs <;> fun_prop)
theorem hasF1 (F : Fam C d) (v) {x₀ : MM 𝕜} (hx : x₀ ∈ InvertibleMatrixSet 𝕜 (Fin 2)) :
    HasFDerivAt (Ph C v) ((Lv C d v (GeneralLinearOfEntries x₀)).comp (lm (InverseInCoordinates x₀))) x₀ := by
  set g := GeneralLinearOfEntries x₀ with hg
  have gv : g.val = Matrix.of x₀ := Gm_val hx
  have iv : Matrix.of (InverseInCoordinates x₀) = (g⁻¹).val := by
    rw [Matrix.coe_units_inv, gv]; rfl
  have ex0 : lm (InverseInCoordinates x₀) x₀ = ex 0 := by
    have : Matrix.of (lm (InverseInCoordinates x₀) x₀) = Matrix.of (ex (0 : MM 𝕜)) := by
      rw [lm_ap, iv, ← ex_val, matrixExpUnit_zero, ← gv, ← Units.val_mul, inv_mul_cancel]
    exact this
  have s := ex_strict (𝕜 := 𝕜)
  let l := s.localInverse ex _ 0
  have l1 : HasFDerivAt l (ContinuousLinearMap.id ℝ (MM 𝕜)) (lm (InverseInCoordinates x₀) x₀) := by
    rw [ex0]; exact s.to_localInverse.hasFDerivAt
  have l2 := l1.comp x₀ (lm (InverseInCoordinates x₀)).hasFDerivAt
  have q0 : (l ∘ lm (InverseInCoordinates x₀)) x₀ = 0 := by
    show l (lm (InverseInCoordinates x₀) x₀) = 0
    rw [ex0]; exact s.localInverse_apply_image
  have w : HasFDerivAt (fun y => C v (g * MatrixExpUnit₃ y)) (Lv C d v g) ((l ∘ lm (InverseInCoordinates x₀)) x₀) := by
    rw [q0]; exact hasF0 F v g
  have c := w.comp x₀ l2
  refine (c.congr_fderiv (by ext; rfl)).congr_of_eventuallyEq ?_
  have ev : ∀ᶠ x in 𝓝 x₀, ex (l (lm (InverseInCoordinates x₀) x)) = lm (InverseInCoordinates x₀) x :=
    ((lm (InverseInCoordinates x₀)).continuous.tendsto x₀).eventually (ex0 ▸ s.eventually_right_inverse)
  filter_upwards [isOpen_invertibleMatrixSet.mem_nhds hx, ev] with x h1 h2
  show C v (GeneralLinearOfEntries x) = C v (g * MatrixExpUnit₃ (l (lm (InverseInCoordinates x₀) x)))
  congr 1
  refine Units.ext ?_
  rw [Units.val_mul, ex_val, Gm_val h1, h2, lm_ap, iv, ← mul_assoc, Units.mul_inv, one_mul]
theorem cdn (F : Fam C d) (n : ℕ) : ∀ v, ContDiffOn ℝ n (Ph C v) (InvertibleMatrixSet 𝕜 (Fin 2)) := by
  induction n with
  | zero =>
    intro v
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (hasF1 F v hx).continuousAt.continuousWithinAt
  | succ n ih =>
    intro v
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_apply isOpen_invertibleMatrixSet.uniqueDiffOn]
    refine ⟨fun x hx => (hasF1 F v hx).differentiableAt.differentiableWithinAt, by simp, fun y => ?_⟩
    have e : ∀ x ∈ InvertibleMatrixSet 𝕜 (Fin 2), fderivWithin ℝ (Ph C v) (InvertibleMatrixSet 𝕜 (Fin 2)) x y =
        ∑ i, Ph C (d (Matrix.of (bs 𝕜 i)) v) x * (rc i ∘L rm y) (InverseInCoordinates x) := fun x hx => by
      rw [fderivWithin_of_isOpen isOpen_invertibleMatrixSet hx, (hasF1 F v hx).fderiv]
      simp [Lv, Ph, leftMul_eq_rightMul]
    refine (ContDiffOn.sum fun i _ => (ih _).mul ?_).congr e
    exact (rc i ∘L rm y).contDiff.comp_contDiffOn (contDiffOn_inverseInCoordinates.of_le (by exact_mod_cast le_top))
theorem smooth (F : Fam C d) (v) : ∃ Φ : MM 𝕜 → ℂ, ContDiffOn ℝ ∞ Φ {x | (Matrix.of x).det ≠ 0} ∧
    ∀ h : G2 𝕜, C v h = Φ h.val :=
  ⟨Ph C v, contDiffOn_infty.2 fun n => cdn F n v, fun h => by show C v h = C v (GeneralLinearOfEntries h.val); rw [Gm_g]⟩
end GT.Bd
