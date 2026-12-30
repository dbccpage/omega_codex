import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Converse
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.BoundedAndSmooth
section
open Matrix Filter Topology
open scoped ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg.Bd
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
open GT.Bd (radial)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
abbrev MM (n : ℕ) (𝕜 : Type) := Fin n → Fin n → 𝕜
def MatrixExpGL₂ (y : MM n 𝕜) : GLFin n 𝕜 := matrixExpGL (Matrix.of y) 1
theorem matrixExpGL_smul (s : ℝ) (Y : MM n 𝕜) : MatrixExpGL₂ (s • Y) = matrixExpGL (Matrix.of Y) s := Units.ext (by
  simp only [MatrixExpGL₂, expG_val]
  congr 1
  ext a b
  simp [RCLike.real_smul_eq_coe_mul])
theorem matrixExpGL_zero : MatrixExpGL₂ (0 : MM n 𝕜) = 1 := by
  simpa using matrixExpGL_smul (𝕜 := 𝕜) 0 0 |>.trans (expG_zero _)
def ex (y : MM n 𝕜) : MM n 𝕜 := fun a b => NormedSpace.exp (Matrix.of y) a b
theorem ex_val (y : MM n 𝕜) : (MatrixExpGL₂ y).val = Matrix.of (ex y) := by
  simp [MatrixExpGL₂, expG_val]; rfl
set_option backward.isDefEq.respectTransparency false in
theorem ex_strict : HasStrictFDerivAt (ex : MM n 𝕜 → MM n 𝕜) ((ContinuousLinearEquiv.refl ℝ (MM n 𝕜) : MM n 𝕜 ≃L[ℝ] MM n 𝕜) : MM n 𝕜 →L[ℝ] MM n 𝕜) 0 := by
  open scoped Matrix.Norms.Operator in
  have : CompleteSpace (SquareMatrix₇ n 𝕜) := FiniteDimensional.complete ℝ _
  let oL : MM n 𝕜 →L[ℝ] SquareMatrix₇ n 𝕜 := LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  let mL : SquareMatrix₇ n 𝕜 →L[ℝ] MM n 𝕜 := LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).symm.toLinearMap
  have h := hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := SquareMatrix₇ n 𝕜)
  have h1 : HasStrictFDerivAt NormedSpace.exp (1 : SquareMatrix₇ n 𝕜 →L[ℝ] SquareMatrix₇ n 𝕜) (oL 0) := by rw [map_zero]; exact h
  have h2 := h1.comp 0 oL.hasStrictFDerivAt
  have h3 := mL.hasStrictFDerivAt.comp 0 h2
  refine h3.congr_fderiv ?_
  ext x a b
  rfl
end RamanujanSelberg.Bd
end
end
section
open Matrix Filter Topology
open scoped ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg.Bd
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
open GT.Bd (radial)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
set_option backward.isDefEq.respectTransparency false in
theorem ex_cont : Continuous (ex : MM n 𝕜 → MM n 𝕜) := by
  open scoped Matrix.Norms.Operator in
  have : CompleteSpace (SquareMatrix₇ n 𝕜) := FiniteDimensional.complete ℝ _
  have h : Continuous (NormedSpace.exp : SquareMatrix₇ n 𝕜 → SquareMatrix₇ n 𝕜) := NormedSpace.exp_continuous
  exact h
theorem inv_matrixExpGL (y : MM n 𝕜) : (MatrixExpGL₂ y)⁻¹ = MatrixExpGL₂ (-y) := by
  rw [← neg_one_smul ℝ y, matrixExpGL_smul, expG_neg]; rfl
theorem continuous_matrixExpGL : Continuous (MatrixExpGL₂ : MM n 𝕜 → GLFin n 𝕜) := by
  have h : ∀ a b, Continuous fun y : MM n 𝕜 => (MatrixExpGL₂ y).val a b := fun a b => by
    simp only [ex_val]
    exact (continuous_apply b).comp ((continuous_apply a).comp ex_cont)
  exact SymplecticTransfer.cont_gl h fun a b => by
    simp only [inv_matrixExpGL]; exact (h a b).comp continuous_neg
structure Fam {V : Type} (C : V → GLFin n 𝕜 → ℂ) (d : SquareMatrix₇ n 𝕜 → V → V) : Prop where
  cont : ∀ v, Continuous (C v)
  der : ∀ v X h, HasDerivAt (fun t : ℝ => C v (h * matrixExpGL X t)) (C (d X v) h) 0
  lin : ∀ v h, ∃ L : SquareMatrix₇ n 𝕜 →ₗ[ℝ] ℂ, ∀ X, C (d X v) h = L X
variable (n 𝕜) in
abbrev bs := Module.finBasis ℝ (MM n 𝕜)
def rc (i : Fin (Module.finrank ℝ (MM n 𝕜))) : MM n 𝕜 →L[ℝ] ℂ := Complex.ofRealCLM ∘L LinearMap.toContinuousLinearMap ((bs 𝕜 n).coord i)
theorem rc_ap (i : Fin (Module.finrank ℝ (MM n 𝕜))) (Y : MM n 𝕜) : rc i Y = (((bs 𝕜 n).repr Y i : ℝ) : ℂ) := rfl
variable {V : Type} {C : V → GLFin n 𝕜 → ℂ} {d : SquareMatrix₇ n 𝕜 → V → V}
variable (C d) in
def LieDerivativeMap (v : V) (h : GLFin n 𝕜) : MM n 𝕜 →L[ℝ] ℂ := ∑ i, C (d (Matrix.of (bs 𝕜 n i)) v) h • rc i
theorem lieDerivativeMap_apply (F : Fam C d) (v h) (Y : MM n 𝕜) : LieDerivativeMap C d v h Y = C (d (Matrix.of Y) v) h := by
  obtain ⟨L, hL⟩ := F.lin v h
  let A : MM n 𝕜 →ₗ[ℝ] ℂ := L ∘ₗ (Matrix.ofLinearEquiv ℝ).toLinearMap
  have e : ∀ Y, C (d (Matrix.of Y) v) h = A Y := fun Y => hL _
  simp only [LieDerivativeMap, e, _root_.sum_apply, _root_.smul_apply, rc_ap, smul_eq_mul]
  conv_rhs => rw [← (bs 𝕜 n).sum_repr Y]
  simp only [map_sum, map_smul, Complex.real_smul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _
theorem continuous_lieDerivativeMap (F : Fam C d) (v) : Continuous (LieDerivativeMap C d v) := by
  show Continuous fun h => ∑ i, C (d (Matrix.of (bs 𝕜 n i)) v) h • rc i
  exact continuous_finsetSum _ fun i _ => (F.cont _).smul continuous_const
theorem hasFDerivAt_comp_mul_matrixExpGL (F : Fam C d) (v) (g : GLFin n 𝕜) : HasFDerivAt (fun y => C v (g * MatrixExpGL₂ y)) (LieDerivativeMap C d v g) 0 := by
  have := radial (w := fun y : MM n 𝕜 => C v (g * MatrixExpGL₂ y)) (L := fun y => LieDerivativeMap C d v (g * MatrixExpGL₂ y)) (fun Y s => ?_)
    ((continuous_lieDerivativeMap F v).comp (continuous_const.mul continuous_matrixExpGL)).continuousAt
  · simpa [matrixExpGL_zero] using this
  · simp only [matrixExpGL_smul, lieDerivativeMap_apply F]
    have h := F.der v (Matrix.of Y) (g * matrixExpGL (Matrix.of Y) s)
    rw [← sub_self s] at h
    refine (h.comp_sub_const s s).congr_of_eventuallyEq (.of_forall fun r => ?_)
    simp only [mul_assoc, ← expG_add, add_sub_cancel]
def GLOfEntries (x : MM n 𝕜) : GLFin n 𝕜 := if h : (Matrix.of x).det ≠ 0 then .mkOfDetNeZero _ h else 1
theorem Gm_val {x : MM n 𝕜} (h : x ∈ InvertibleMatrixSet 𝕜 (Fin n)) : (GLOfEntries x).val = Matrix.of x := by
  rw [GLOfEntries, dif_pos (show (Matrix.of x).det ≠ 0 from h)]; rfl
theorem Gm_g (g : GLFin n 𝕜) : GLOfEntries g.val = g := Units.ext (Gm_val (ent_mem g))
variable (C) in
def FamilyOnMatrixEntries (v : V) (x : MM n 𝕜) : ℂ := C v (GLOfEntries x)
def rm (y : MM n 𝕜) : MM n 𝕜 →L[ℝ] MM n 𝕜 := LinearMap.toContinuousLinearMap
  { toFun := fun z a b => (Matrix.of z * Matrix.of y) a b
    map_add' := fun z z' => funext₂ fun a b => by
      show ((Matrix.of z + Matrix.of z') * Matrix.of y) a b = _
      rw [Matrix.add_mul]; rfl
    map_smul' := fun c z => funext₂ fun a b => by
      show ((c • Matrix.of z) * Matrix.of y) a b = _
      rw [Matrix.smul_mul]; rfl }
def lm (z : MM n 𝕜) : MM n 𝕜 →L[ℝ] MM n 𝕜 := LinearMap.toContinuousLinearMap
  { toFun := fun y a b => (Matrix.of z * Matrix.of y) a b
    map_add' := fun y y' => funext₂ fun a b => by
      show (Matrix.of z * (Matrix.of y + Matrix.of y')) a b = _
      rw [Matrix.mul_add]; rfl
    map_smul' := fun c y => funext₂ fun a b => by
      show (Matrix.of z * (c • Matrix.of y)) a b = _
      rw [Matrix.mul_smul]; rfl }
theorem of_rightMul_apply (y z : MM n 𝕜) : Matrix.of (rm y z) = Matrix.of z * Matrix.of y := rfl
theorem lm_ap (y z : MM n 𝕜) : Matrix.of (lm z y) = Matrix.of z * Matrix.of y := rfl
theorem leftMul_eq_rightMul_swap (y z : MM n 𝕜) : lm z y = rm y z := rfl
def InverseEntries (x : MM n 𝕜) : MM n 𝕜 := fun a b => (Matrix.of x)⁻¹ a b
theorem contDiffOn_inverseEntries : ContDiffOn ℝ ∞ (InverseEntries : MM n 𝕜 → MM n 𝕜) (InvertibleMatrixSet 𝕜 (Fin n)) := fun x hx => ContDiffAt.contDiffWithinAt (by
  refine contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ?_
  simp only [InverseEntries, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine (contDiff_det_matrixOf.contDiffAt.inv hx).mul (contDiff_det_of_entries fun a b => ?_).contDiffAt
  simp only [updateRow_apply, of_apply]; split_ifs <;> fun_prop)
theorem hasFDerivAt_family_in_entries (F : Fam C d) (v) {x₀ : MM n 𝕜} (hx : x₀ ∈ InvertibleMatrixSet 𝕜 (Fin n)) :
    HasFDerivAt (FamilyOnMatrixEntries C v) ((LieDerivativeMap C d v (GLOfEntries x₀)).comp (lm (InverseEntries x₀))) x₀ := by
  set g := GLOfEntries x₀ with hg
  have gv : g.val = Matrix.of x₀ := Gm_val hx
  have iv : Matrix.of (InverseEntries x₀) = (g⁻¹).val := by
    rw [Matrix.coe_units_inv, gv]; rfl
  have ex0 : lm (InverseEntries x₀) x₀ = ex 0 := by
    have : Matrix.of (lm (InverseEntries x₀) x₀) = Matrix.of (ex (0 : MM n 𝕜)) := by
      rw [lm_ap, iv, ← ex_val, matrixExpGL_zero, ← gv, ← Units.val_mul, inv_mul_cancel]
    exact this
  have s := ex_strict (𝕜 := 𝕜) (n := n)
  let l := s.localInverse ex _ 0
  have l1 : HasFDerivAt l (ContinuousLinearMap.id ℝ (MM n 𝕜)) (lm (InverseEntries x₀) x₀) := by
    rw [ex0]; exact s.to_localInverse.hasFDerivAt
  have l2 := l1.comp x₀ (lm (InverseEntries x₀)).hasFDerivAt
  have q0 : (l ∘ lm (InverseEntries x₀)) x₀ = 0 := by
    show l (lm (InverseEntries x₀) x₀) = 0
    rw [ex0]; exact s.localInverse_apply_image
  have w : HasFDerivAt (fun y => C v (g * MatrixExpGL₂ y)) (LieDerivativeMap C d v g) ((l ∘ lm (InverseEntries x₀)) x₀) := by
    rw [q0]; exact hasFDerivAt_comp_mul_matrixExpGL F v g
  have c := w.comp x₀ l2
  refine (c.congr_fderiv (by ext; rfl)).congr_of_eventuallyEq ?_
  have ev : ∀ᶠ x in 𝓝 x₀, ex (l (lm (InverseEntries x₀) x)) = lm (InverseEntries x₀) x :=
    ((lm (InverseEntries x₀)).continuous.tendsto x₀).eventually (ex0 ▸ s.eventually_right_inverse)
  filter_upwards [isOpen_invertibleMatrixSet.mem_nhds hx, ev] with x h1 h2
  show C v (GLOfEntries x) = C v (g * MatrixExpGL₂ (l (lm (InverseEntries x₀) x)))
  congr 1
  refine Units.ext ?_
  rw [Units.val_mul, ex_val, Gm_val h1, h2, lm_ap, iv, ← mul_assoc, Units.mul_inv, one_mul]
theorem cdn (F : Fam C d) (m : ℕ) : ∀ v, ContDiffOn ℝ m (FamilyOnMatrixEntries C v) (InvertibleMatrixSet 𝕜 (Fin n)) := by
  induction m with
  | zero =>
    intro v
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (hasFDerivAt_family_in_entries F v hx).continuousAt.continuousWithinAt
  | succ m ih =>
    intro v
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_apply isOpen_invertibleMatrixSet.uniqueDiffOn]
    refine ⟨fun x hx => (hasFDerivAt_family_in_entries F v hx).differentiableAt.differentiableWithinAt, by simp, fun y => ?_⟩
    have e : ∀ x ∈ InvertibleMatrixSet 𝕜 (Fin n), fderivWithin ℝ (FamilyOnMatrixEntries C v) (InvertibleMatrixSet 𝕜 (Fin n)) x y =
        ∑ i, FamilyOnMatrixEntries C (d (Matrix.of (bs 𝕜 n i)) v) x * (rc i ∘L rm y) (InverseEntries x) := fun x hx => by
      rw [fderivWithin_of_isOpen isOpen_invertibleMatrixSet hx, (hasFDerivAt_family_in_entries F v hx).fderiv]
      simp [LieDerivativeMap, FamilyOnMatrixEntries, leftMul_eq_rightMul_swap]
    refine (ContDiffOn.sum fun i _ => (ih _).mul ?_).congr e
    exact (rc i ∘L rm y).contDiff.comp_contDiffOn (contDiffOn_inverseEntries.of_le (by exact_mod_cast le_top))
theorem smooth (F : Fam C d) (v) : ∃ Φ : MM n 𝕜 → ℂ, ContDiffOn ℝ ∞ Φ {x | (Matrix.of x).det ≠ 0} ∧
    ∀ h : GLFin n 𝕜, C v h = Φ h.val :=
  ⟨FamilyOnMatrixEntries C v, contDiffOn_infty.2 fun m => cdn F m v, fun h => by show C v h = C v (GLOfEntries h.val); rw [Gm_g]⟩
end RamanujanSelberg.Bd
end
end
section
open NumberField Set Filter Topology Function MeasureTheory Matrix
open scoped ContDiff Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg.Bd
open AutomorphicRepresentationsGL LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath
open AutomorphicRepresentationsGL.Loc (ent hasDerivAt_mul_expG_fderiv)
theorem exists_linearMap_lieDeriv_eq {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {f : GLFin n 𝕜 → ℂ} (h : SmoothG f) :
    ∃ A : GLFin n 𝕜 → SquareMatrix₇ n 𝕜 →ₗ[ℝ] ℂ, ∀ g X, lieDerivativeAlong (MonoidHom.id _) X f g = A g X := by
  obtain ⟨F, hF, e⟩ := h
  refine ⟨fun g => (fderiv ℝ F (ent g)).toLinearMap ∘ₗ
    { toFun := fun X a b => (g.val * X) a b
      map_add' := fun X Y => funext₂ fun a b => by
        show (g.val * (X + Y)) a b = _
        rw [Matrix.mul_add]; rfl
      map_smul' := fun c X => funext₂ fun a b => by
        show (g.val * (c • X)) a b = _
        rw [Matrix.mul_smul]; rfl }, fun g X => (hasDerivAt_mul_expG_fderiv hF e X g).deriv⟩
end RamanujanSelberg.Bd
namespace RamanujanSelberg
theorem bdd : Bdd := fun K _ _ n π hn hu ψ hψ h0 =>
  { cont := ((LocalCoefficients.inv K _ π).2.2.1 ψ hψ.1).1
    inv := ((LocalCoefficients.inv K _ π).2.2.1 ψ hψ.1).2
    cen := fun z => by
      obtain ⟨c, hc, -⟩ := LocalCoefficients.cc K n π hn
      exact ⟨c.χ z, hc ψ hψ.1 z⟩
    bdd := GT.Bd.fin_bdd hn hu hψ h0
    cusp := by
      obtain ⟨-, μ, D, hμ, hD, H⟩ := π.2
      exact (H.1.1 ⟨ψ, hψ.1, rfl⟩).2.2.2
    ne := h0 }
theorem smFam : LieClosedFamilySmooth := fun 𝕜 _ n V C d hc hd hl v =>
  Bd.smooth (C := C) (d := d) ⟨hc, hd, fun v h => ⟨(hl v h).mk' _, fun X => rfl⟩⟩ v
theorem smT : SmT := fun K _ _ n π 𝕜 _ j P T cj hP hT f hf g => by
  let C : P → GLFin n 𝕜 → ℂ := fun f h => T f.1 (g * j h)
  let d : SquareMatrix₇ n 𝕜 → P → P := fun X f => ⟨AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X f.1, (hP _ f.2).2.2.2 X⟩
  have F : Bd.Fam C d :=
    { cont := fun f => ((LocalCoefficients.inv K _ π).2.2.1 _ (hT _ f.2).1).1.comp (continuous_const.mul cj)
      der := fun f X h => by
        have := (hT _ f.2).2.2 X (g * j h)
        simpa only [C, d, map_mul, mul_assoc] using this
      lin := fun f h => by
        obtain ⟨A, hA⟩ := Bd.exists_linearMap_lieDeriv_eq (hP _ f.2).1
        have e1 : ∀ X Y, AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) (X + Y) f.1 = AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X f.1 + AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) Y f.1 :=
          fun X Y => funext fun g => by simp only [Pi.add_apply, hA, map_add]
        have e2 : ∀ (c : ℝ) X, AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) (c • X) f.1 = (c : ℂ) • AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X f.1 :=
          fun c X => funext fun g => by simp only [Pi.smul_apply, hA, map_smul, Complex.real_smul, smul_eq_mul]
        exact ⟨{ toFun := fun X => T (AutomorphicRepresentationsGL.lieDerivativeAlong (MonoidHom.id _) X f.1) (g * j h)
                 map_add' := fun X Y => by rw [e1, map_add]; rfl
                 map_smul' := fun c X => by
                   rw [e2, map_smul]
                   simp [Complex.real_smul] }, fun X => rfl⟩ }
  exact Bd.smooth F ⟨f, hf⟩
end RamanujanSelberg
end
end
