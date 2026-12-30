import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.CompactSubgroupsHaarMeasures
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.S0
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {w : Ov v}
variable (w) in
open Classical in
def pick {P : Ov v → Type} (p : P w) (q : P (cO w)) (u : Ov v) : P u :=
  if h : u = w then h ▸ p else ((placeOver_eq_or_eq_conj w u).resolve_left h) ▸ q
open Classical in
theorem pick_w {P : Ov v → Type} (p : P w) (q : P (cO w)) : pick w p q w = p := by simp [pick]
open Classical in
theorem pick_conjPlace (hw : cP w.1 ≠ w.1) {P : Ov v → Type} (p : P w) (q : P (cO w)) : pick w p q (cO w) = q := by
  have : cO w ≠ w := fun e => hw (congrArg Subtype.val e)
  simp [pick, this]
theorem oddUnitaryForm_transpose {A : Type} [CommRing A] : (OddFormMatrix n A)ᵀ = OddFormMatrix n A := by simp [OddFormMatrix, EvenFormMatrix, fromBlocks_transpose]
theorem oddUnitaryForm_map_ringHom {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : (OddFormMatrix n A).map f = OddFormMatrix n B := by
  simp [OddFormMatrix, EvenFormMatrix, fromBlocks_map]
theorem SG_mul_self {A : Type} [CommRing A] : OddFormMatrix n A * OddFormMatrix n A = 1 := by simp [OddFormMatrix, EvenFormMatrix, fromBlocks_multiply]
theorem S_conj_mul {A : Type} [CommRing A] (X Y : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A) :
    (OddFormMatrix n A * X * OddFormMatrix n A) * (OddFormMatrix n A * Y * OddFormMatrix n A) = OddFormMatrix n A * (X * Y) * OddFormMatrix n A := by
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (OddFormMatrix n A) (OddFormMatrix n A), SG_mul_self, Matrix.one_mul]
variable (w) in
def cw : Fv E w.1 →+* Fv E (cO w).1 := cL (coe_conjPlaceOver w).symm
variable (w) in
def cw' : Fv E (cO w).1 →+* Fv E w.1 := cL (conjPlace_conjPlace₆ w.1)
theorem conjCompletionInv_conjCompletion (x : Fv E w.1) : cw' w (cw w x) = x := cL_cL' _ _ x
theorem conjCompletion_conjCompletionInv (y : Fv E (cO w).1) : cw w (cw' w y) = y := cL_cL' _ _ y
theorem continuous_conjCompletion : Continuous (cw w) := cL_cont _
theorem cw'_cont : Continuous (cw' w) := cL_cont _
variable (w) in
def bOf (A : GL (OddUnitaryIndex n) (Fv E w.1)) : GL (OddUnitaryIndex n) (Fv E (cO w).1) :=
  ⟨((OddFormMatrix n _ * (A⁻¹).val * OddFormMatrix n _)ᵀ).map (cw w), ((OddFormMatrix n _ * A.val * OddFormMatrix n _)ᵀ).map (cw w), by
    rw [← Matrix.map_mul, ← transpose_mul, S_conj_mul, A.mul_inv, Matrix.mul_one, SG_mul_self, transpose_one,
      Matrix.map_one _ (map_zero _) (map_one _)], by
    rw [← Matrix.map_mul, ← transpose_mul, S_conj_mul, A.inv_mul, Matrix.mul_one, SG_mul_self, transpose_one,
      Matrix.map_one _ (map_zero _) (map_one _)]⟩
theorem bOf_val (A : GL (OddUnitaryIndex n) (Fv E w.1)) : (bOf w A).val = ((OddFormMatrix n _ * (A⁻¹).val * OddFormMatrix n _)ᵀ).map (cw w) := rfl
theorem star_map (g : GL (OddUnitaryIndex n) (SemilocalCompletion v)) : (g.valᴴ).map (evO w) = ((gw (cO w) g).val.map (cw' w))ᵀ := by
  ext i j; simp only [Matrix.map_apply, conjTranspose_apply, transpose_apply, placeComponent_val_apply, semilocalEval_star]; rfl
theorem star_map' (g : GL (OddUnitaryIndex n) (SemilocalCompletion v)) : (g.valᴴ).map (evO (cO w)) = ((gw w g).val.map (cw w))ᵀ := by
  ext i j; simp only [Matrix.map_apply, conjTranspose_apply, transpose_apply, placeComponent_val_apply, semilocalEval_conjPlaceOver_star]; rfl
theorem gcw (g : LocalOddUnitary n v) : gw (cO w) g.1 = bOf w (gw w g.1) := by
  have hH : (mat g)ᴴ = OddFormMatrix n _ * mat g⁻¹ * OddFormMatrix n _ := by
    rw [mat_inv SG_mul_self g]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (OddFormMatrix n _) (OddFormMatrix n _), SG_mul_self, Matrix.one_mul, Matrix.mul_one]
  have h2 := congrArg (Matrix.map · (evO w)) hH
  have e1 : (mat g⁻¹).map (evO w) = ((gw w g.1)⁻¹).val := by rw [← map_inv]; rfl
  simp only [star_map, Matrix.map_mul] at h2
  rw [oddUnitaryForm_map_ringHom, e1] at h2
  refine Units.ext (Matrix.ext fun i j => ?_)
  have h3 := congrFun (congrFun h2 j) i
  simp only [transpose_apply, Matrix.map_apply] at h3
  rw [bOf_val, Matrix.map_apply, transpose_apply, ← conjCompletion_conjCompletionInv ((gw (cO w) g.1).val i j), h3]
theorem map_conjCompletion_map_inv (X : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (Fv E w.1)) : (X.map (cw w)).map (cw' w) = X :=
  Matrix.ext fun i j => conjCompletionInv_conjCompletion (w := w) _
theorem S_inv_S (A : GL (OddUnitaryIndex n) (Fv E w.1)) : A.val * OddFormMatrix n _ * (OddFormMatrix n _ * (A⁻¹).val * OddFormMatrix n _) = OddFormMatrix n _ := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (OddFormMatrix n _) (OddFormMatrix n _), SG_mul_self, Matrix.one_mul, ← Matrix.mul_assoc A.val, A.mul_inv, Matrix.one_mul]
variable (w) in
def glOfPlaceComponent (A : GL (OddUnitaryIndex n) (Fv E w.1)) : GL (OddUnitaryIndex n) (SemilocalCompletion v) := semilocalGLOfComponents (pick w (P := fun u => GL (OddUnitaryIndex n) (Fv E u.1)) A (bOf w A))
theorem gw_glOfPlaceComponent_self (A : GL (OddUnitaryIndex n) (Fv E w.1)) : gw w (glOfPlaceComponent w A) = A := by simp [glOfPlaceComponent, pick_w]
theorem gw_cO_glOfPlaceComponent (hw : cP w.1 ≠ w.1) (A : GL (OddUnitaryIndex n) (Fv E w.1)) : gw (cO w) (glOfPlaceComponent w A) = bOf w A := by
  rw [glOfPlaceComponent, placeComponent_mkGL, pick_conjPlace hw]
theorem glOfPlaceComponent_mem_unitaryGroup (hw : cP w.1 ≠ w.1) (A : GL (OddUnitaryIndex n) (Fv E w.1)) : glOfPlaceComponent w A ∈ UG (OddFormMatrix n (SemilocalCompletion v)) := by
  show (glOfPlaceComponent w A).val * OddFormMatrix n _ * (glOfPlaceComponent w A).valᴴ = OddFormMatrix n _
  suffices h : ∀ u, ((glOfPlaceComponent w A).val * OddFormMatrix n _ * (glOfPlaceComponent w A).valᴴ).map (evO u) = (OddFormMatrix n (SemilocalCompletion v)).map (evO u) from
    Matrix.ext fun i j => localAlgebra_ext fun u => congrFun (congrFun (h u) i) j
  intro u
  rcases placeOver_eq_or_eq_conj w u with rfl | rfl
  · rw [Matrix.map_mul, Matrix.map_mul, star_map, oddUnitaryForm_map_ringHom, ← placeComponent_val, gw_glOfPlaceComponent_self, gw_cO_glOfPlaceComponent hw, bOf_val, map_conjCompletion_map_inv,
      transpose_transpose, S_inv_S]
  · rw [Matrix.map_mul, Matrix.map_mul, star_map', oddUnitaryForm_map_ringHom, ← placeComponent_val, gw_cO_glOfPlaceComponent hw, gw_glOfPlaceComponent_self, bOf_val,
      ← oddUnitaryForm_map_ringHom (cw w), ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]
    congr 1
    rw [Matrix.mul_assoc, ← oddUnitaryForm_transpose (A := Fv E w.1), ← transpose_mul, ← transpose_mul, oddUnitaryForm_transpose, ← Matrix.mul_assoc]
    rw [show A.val * OddFormMatrix n _ * (OddFormMatrix n _ * (A⁻¹).val) * OddFormMatrix n _ = A.val * OddFormMatrix n _ * (OddFormMatrix n _ * (A⁻¹).val * OddFormMatrix n _) by
      simp only [Matrix.mul_assoc], S_inv_S, oddUnitaryForm_transpose]
def rI (a : GL (Fin (2 * n + 1)) (Fv E w.1)) : GL (OddUnitaryIndex n) (Fv E w.1) :=
  Units.map (reindexAlgEquiv (Fv E w.1) (Fv E w.1) (ixE n)).symm.toMulEquiv.toMonoidHom a
theorem rI_val_apply (a : GL (Fin (2 * n + 1)) (Fv E w.1)) (i j) : (rI a).val i j = a.val (ixE n i) (ixE n j) := rfl
theorem continuous_reindexOddUnitary : Continuous (rI (n := n) (w := w)) :=
  cont_gl (fun i j => gl_entry_cont _ _) fun i j => gl_inv_entry_cont _ _
theorem toGL_entry (g : LocalOddUnitary n v) (i j) : (toGL w g).val i j = (gw w g.1).val ((ixE n).symm i) ((ixE n).symm j) := rfl
theorem toGL_cont : Continuous (toGL (n := n) w) :=
  cont_gl (fun i j => (gl_entry_cont ((ixE n).symm i) ((ixE n).symm j)).comp ((continuous_semilocalGLComponent w).comp continuous_subtype_val))
    fun i j => (gl_inv_entry_cont ((ixE n).symm i) ((ixE n).symm j)).comp ((continuous_semilocalGLComponent w).comp continuous_subtype_val)
theorem bOf_cont : Continuous (bOf (n := n) w) :=
  cont_gl (fun i j => continuous_conjCompletion.comp (((continuous_const.matrix_mul Units.continuous_coe_inv).matrix_mul
      continuous_const).matrix_transpose.matrix_elem i j))
    fun i j => continuous_conjCompletion.comp (((continuous_const.matrix_mul Units.continuous_val).matrix_mul
      continuous_const).matrix_transpose.matrix_elem i j)
def tgE (hw : cP w.1 ≠ w.1) : LocalOddUnitary n v ≃ₜ* GL (Fin (2 * n + 1)) (Fv E w.1) where
  toFun := toGL w
  invFun a := ⟨glOfPlaceComponent w (rI a), glOfPlaceComponent_mem_unitaryGroup hw _⟩
  left_inv g := Subtype.ext (semilocalGL_ext fun u => by
    rcases placeOver_eq_or_eq_conj w u with rfl | rfl
    · rw [gw_glOfPlaceComponent_self]; exact Units.ext (Matrix.ext fun i j => by rw [rI_val_apply, toGL_entry]; simp)
    · rw [gw_cO_glOfPlaceComponent hw, gcw g]; congr 1; exact Units.ext (Matrix.ext fun i j => by rw [rI_val_apply, toGL_entry]; simp))
  right_inv a := Units.ext (Matrix.ext fun i j => by
    rw [toGL_entry]; simp only [gw_glOfPlaceComponent_self, rI_val_apply, Equiv.apply_symm_apply])
  map_mul' := map_mul _
  continuous_toFun := toGL_cont
  continuous_invFun := continuous_unitaryGroupOfForm_of_matrix SG_mul_self (Units.continuous_val.comp (continuous_of_continuous_placeComponent fun u => by
    rcases placeOver_eq_or_eq_conj w u with rfl | rfl
    · simp only [gw_glOfPlaceComponent_self]; exact continuous_reindexOddUnitary
    · simp only [gw_cO_glOfPlaceComponent hw]; exact bOf_cont.comp continuous_reindexOddUnitary))
theorem splitPlaceEquiv_apply (hw : cP w.1 ≠ w.1) (g : LocalOddUnitary n v) : tgE hw g = toGL w g := rfl
end UnitaryLift.S0
