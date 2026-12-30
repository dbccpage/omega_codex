import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.FixedUniformiser
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
section gen
variable {A : Type} [CommRing A] [StarRing A] {n : ℕ}
def sw : OddUnitaryIndex n → OddUnitaryIndex n := Sum.map Sum.swap id
@[simp] theorem oddIndexSwap_oddIndexSwap (a : OddUnitaryIndex n) : sw (sw a) = a := by rcases a with (a | a) | a <;> rfl
theorem oddFormMatrix_mul_mul_apply (X : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) A) (i j) : (OddFormMatrix n A * X * OddFormMatrix n A) i j = X (sw i) (sw j) := by
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp [OddFormMatrix, EvenFormMatrix, sw, mul_apply, Fintype.sum_sum_type, one_apply]
theorem mat_inv_apply (g : GG n A) (i j) : mat g⁻¹ i j = star (mat g (sw j) (sw i)) := by
  rw [mat_inv oddFormMatrix_mul_self, oddFormMatrix_mul_mul_apply]; rfl
theorem star_mat (g : GG n A) (i j) : star (mat g i j) = mat g⁻¹ (sw j) (sw i) := by simp [mat_inv_apply]
theorem indexEquiv_swap_eq_rev₂ (a : OddUnitaryIndex n) : ixE n (sw a) = (ixE n a).rev := by
  rcases a with (a | a) | a <;> ext <;> simp [ixE, sw, Fin.val_rev] <;> omega
theorem sw_ixE_symm_eq_rev₂ (a : Fin (2 * n + 1)) : sw ((ixE n).symm a) = (ixE n).symm a.rev := by
  rw [Equiv.eq_symm_apply, indexEquiv_swap_eq_rev₂, Equiv.apply_symm_apply]
theorem borelWeight_eq_sub_indexEquiv (a : OddUnitaryIndex n) : wG (wtB n) a = n - (ixE n a : ℕ) := by
  rcases a with (a | a) | a <;> simp [ixE, wG, wtB]
  omega
theorem wG_wtB_sw_eq_neg (a : OddUnitaryIndex n) : wG (wtB n) (sw a) = -wG (wtB n) a := by
  rcases a with (a | a) | a <;> simp [sw, wG, wtB]
theorem wG_wtQ_sw_eq_neg (j : ℕ) (a : OddUnitaryIndex n) : wG (maximalParabolicWeight n j) (sw a) = -wG (maximalParabolicWeight n j) a := by
  rcases a with (a | a) | a <;> simp [sw, wG, maximalParabolicWeight] <;> split_ifs <;> simp
def firstSuperdiagSum {R : Type} [AddCommMonoid R] (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) R) : R :=
  ∑ i : Fin n, M ⟨i, by omega⟩ ⟨i + 1, by omega⟩
def lastSuperdiagSum {R : Type} [AddCommMonoid R] (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) R) : R :=
  ∑ i : Fin n, M ⟨n + i, by omega⟩ ⟨n + i + 1, by omega⟩
theorem whittakerArg_eq_firstSuperdiagSum (x : GG n A) : whittakerArgument x = firstSuperdiagSum ((mat x).submatrix (ixE n).symm (ixE n).symm) := by
  rw [whittakerArgument, superdiagonalSum_fin, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : (ixE n).symm ⟨i, by omega⟩ = .inl (.inl i) := (ixE n).symm_apply_eq.2 rfl
  rw [submatrix_apply, e1]
  by_cases h : (i : ℕ) + 1 = n
  · have e2 : (ixE n).symm ⟨i + 1, by omega⟩ = .inr () := (ixE n).symm_apply_eq.2 (Fin.ext h)
    rw [e2, Finset.sum_eq_zero fun j _ => if_neg (by omega)]
    simp [eA, h]
  · have e2 : (ixE n).symm ⟨i + 1, by omega⟩ = .inl (.inl ⟨i + 1, by omega⟩) := (ixE n).symm_apply_eq.2 rfl
    rw [e2, Finset.sum_eq_single ⟨i + 1, by omega⟩ (fun j _ e => if_neg fun e' => e (Fin.ext e')) (by simp)]
    simp [eA, h, toBlocks₁₁]
theorem star_whittakerArg_eq_neg_lastSuperdiagSum {x : GG n A} (hx : x ∈ OddUnitaryBorelRadical n A) :
    star (whittakerArgument x) = -lastSuperdiagSum ((mat x).submatrix (ixE n).symm (ixE n).symm) := by
  rw [← neg_neg (whittakerArgument x), ← whittakerArg_inv hx, star_neg, whittakerArg_eq_firstSuperdiagSum, firstSuperdiagSum, lastSuperdiagSum, star_sum]
  congr 1
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  simp only [submatrix_apply, mat_inv_apply, star_star, sw_ixE_symm_eq_rev₂]
  congr 2 <;> ext <;> simp [Fin.val_rev] <;> omega
end gen
def glReindexEquiv {R ι κ : Type} [CommRing R] [TopologicalSpace R] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) : GL ι R ≃ₜ* GL κ R where
  toMulEquiv := Units.mapEquiv (reindexAlgEquiv R R e).toMulEquiv
  continuous_toFun := cont_gl (fun i j => gl_entry_cont _ _) fun i j => gl_inv_entry_cont _ _
  continuous_invFun := cont_gl (fun i j => gl_entry_cont _ _) fun i j => gl_inv_entry_cont _ _
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem toGL_eq (w : Ov v) (g : LocalOddUnitary n v) : toGL w g = glReindexEquiv (ixE n) (gw w g.1) := rfl
theorem toGL_apply (w : Ov v) (g : LocalOddUnitary n v) (a b) :
    (toGL w g).val a b = evO w (mat g ((ixE n).symm a) ((ixE n).symm b)) := rfl
theorem toGL_apply_indexEquiv (w : Ov v) (g : LocalOddUnitary n v) (a b) : (toGL w g).val (ixE n a) (ixE n b) = evO w (mat g a b) := by
  simp [toGL_apply]
theorem toGL_inv_apply_indexEquiv (w : Ov v) (g : LocalOddUnitary n v) (a b) : ((toGL w g)⁻¹).val (ixE n a) (ixE n b) = evO w (mat g⁻¹ a b) := by
  rw [← map_inv, toGL_apply_indexEquiv]
theorem evalAt_conjPlace_mat (w : Ov v) (g : LocalOddUnitary n v) (a b) : evO (cO w) (mat g a b) = cW w (evO w (mat g⁻¹ (sw b) (sw a))) := by
  rw [← star_mat, ← evalAt_conjPlace_star_eq_completionConj, star_star]
theorem toGL_conjPlace_apply (w : Ov v) (g : LocalOddUnitary n v) (a b) :
    (toGL (cO w) g).val a b = cW w (((toGL w g)⁻¹).val b.rev a.rev) := by
  rw [← map_inv, toGL_apply, toGL_apply, evalAt_conjPlace_mat, sw_ixE_symm_eq_rev₂, sw_ixE_symm_eq_rev₂]
theorem toGL_cont (w : Ov v) : Continuous (toGL (n := n) w) :=
  (glReindexEquiv (ixE n)).continuous.comp ((continuous_semilocalGLComponent w).comp continuous_subtype_val)
theorem toGL_inj (w : Ov v) : Function.Injective (toGL (n := n) w) := fun g h e => unitaryGroup_ext_mat (by
  ext a b
  refine localAlgebra_ext_conj_place w (by rw [← toGL_apply_indexEquiv, e, toGL_apply_indexEquiv]) ?_
  rw [← toGL_apply_indexEquiv, ← toGL_apply_indexEquiv, toGL_conjPlace_apply, toGL_conjPlace_apply, e])
theorem toGL_det (w : Ov v) (g : LocalOddUnitary n v) : (toGL w g).val.det = evO w (mat g).det :=
  (det_reindex_self (ixE n) _).trans (placeComponent_det w g.1)
theorem toGL_mem_integralGLSubgroup (w : Ov v) {g : LocalOddUnitary n v} : toGL w g ∈ IntegralGLSubgroup w.1 _ ↔ g ∈ OddUnitaryIntegralPoints n v := by
  rw [mem_integralGLSubgroup]
  refine ⟨fun h => mem_oddUnitaryIntegralPoints_iff.2 fun a b => ?_, fun h => ⟨fun a b => (norm_semilocalEval_le _ _).trans (mem_oddUnitaryIntegralPoints_iff.1 h _ _), fun a b => ?_⟩⟩
  · rw [semilocalCompletion_norm_eq_max w, ← toGL_apply_indexEquiv, ← toGL_apply_indexEquiv, toGL_conjPlace_apply, norm_completionConj]
    exact max_le (h.1 _ _) (h.2 _ _)
  · rw [← map_inv]; exact (norm_semilocalEval_le _ _).trans (mem_oddUnitaryIntegralPoints_iff.1 (inv_mem h) _ _)
theorem mem_unitaryRadical_iff_component (w : Ov v) {wt : OddUnitaryIndex n → ℤ} (hw : ∀ a, wt (sw a) = -wt a) {g : LocalOddUnitary n v} :
    g ∈ unitaryUnipotentRadical (OddFormMatrix n _) wt ↔ Rad wt (gw w g.1).val := by
  refine ⟨fun h => (mem_unitaryRadical_iff.1 h).map _, fun h => mem_unitaryRadical_iff.2 fun a b e => localAlgebra_ext_conj_place w ?_ ?_⟩
  · simpa [one_apply, apply_ite (evO w), placeComponent_val_apply] using h a b e
  · have : evO w (mat g⁻¹ (sw b) (sw a)) = _ :=
      h.inv (gw w g.1).inv_mul (sw b) (sw a) (by rw [hw, hw]; exact neg_le_neg e)
    rw [evalAt_conjPlace_mat, this]
    by_cases e : a = b
    · subst e; rw [one_apply_eq, one_apply_eq, map_one, map_one]
    · rw [one_apply_ne e, one_apply_ne fun e' => e (by simpa using (congrArg sw e').symm), map_zero, map_zero]
theorem toGL_rad (w : Ov v) {wt : OddUnitaryIndex n → ℤ} (hw : ∀ a, wt (sw a) = -wt a) {g : LocalOddUnitary n v} :
    Rad (wt ∘ (ixE n).symm) (toGL w g).val ↔ g ∈ unitaryUnipotentRadical (OddFormMatrix n _) wt := by
  rw [mem_unitaryRadical_iff_component w hw]
  refine ⟨fun h a b e => ?_, fun h a b e => ?_⟩
  · have := h (ixE n a) (ixE n b) (by simpa using e)
    rw [toGL_apply_indexEquiv] at this
    simpa [one_apply, placeComponent_val_apply] using this
  · simpa [one_apply, placeComponent_val_apply, toGL_apply] using h _ _ e
theorem unitriangular_toGL_iff_mem_borelRadical (w : Ov v) {g : LocalOddUnitary n v} : UniT (toGL w g) ↔ g ∈ OddUnitaryBorelRadical n (SemilocalCompletion v) := by
  rw [← toGL_rad w wG_wtB_sw_eq_neg]
  refine isUnitriangular_iff_radical fun a b e => ?_
  simp only [Function.comp, borelWeight_eq_sub_indexEquiv, Equiv.apply_symm_apply]; omega
theorem evalAt_whittakerArg (w : Ov v) (x : LocalOddUnitary n v) : evO w (whittakerArgument x) = firstSuperdiagSum (toGL w x).val := by
  rw [whittakerArg_eq_firstSuperdiagSum, firstSuperdiagSum, map_sum]; rfl
theorem evalAt_star_whittakerArg (w : Ov v) {x : LocalOddUnitary n v} (hx : x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) :
    evO w (star (whittakerArgument x)) = -lastSuperdiagSum (toGL w x).val := by
  rw [star_whittakerArg_eq_neg_lastSuperdiagSum hx, map_neg, lastSuperdiagSum, map_sum]; rfl
theorem semilocalChar_of_split {ψ : Psi v} (h : IsUnramifiedAdditiveDatum ψ) (hs : Split v) (w : Ov v) (x : SemilocalCompletion v) :
    semilocalAddChar₂ ψ x = ψ w (evO w x + evO w (star x)) := by
  rw [semilocalAddChar₂, prod_placesOver_of_split hs w, AddChar.map_add_eq_mul, Circle.coe_mul, ← h.cW w (evO w (star x)),
    ← evalAt_conjPlace_star_eq_completionConj, star_star]
theorem semilocalChar_of_not_split (ψ : Psi v) (hs : ¬ Split v) (w : Ov v) (x : SemilocalCompletion v) : semilocalAddChar₂ ψ x = ψ w (evO w x) := prod_placesOver_of_not_split hs w _
theorem semilocalChar_whittakerArg_of_split {ψ : Psi v} (h : IsUnramifiedAdditiveDatum ψ) (hs : Split v) (w : Ov v) {x : LocalOddUnitary n v} (hx : x ∈ OddUnitaryBorelRadical n (SemilocalCompletion v)) :
    semilocalAddChar₂ ψ (whittakerArgument x) = ψ w (firstSuperdiagSum (toGL w x).val - lastSuperdiagSum (toGL w x).val) := by
  rw [semilocalChar_of_split h hs w, evalAt_whittakerArg, evalAt_star_whittakerArg w hx, sub_eq_add_neg]
theorem herm_ext (w : Ov v) {ι : Type} {X Y : Matrix ι ι (SemilocalCompletion v)} (hX : Xᴴ = X) (hY : Yᴴ = Y)
    (h : X.map (evO w) = Y.map (evO w)) : X = Y := Matrix.ext fun i j =>
  localAlgebra_ext_star w (congrFun (congrFun h i) j) (by
    rw [← conjTranspose_apply, ← conjTranspose_apply, hX, hY]; exact congrFun (congrFun h j) i)
def splitM (w : Ov v) (γ : GL (OddUnitaryIndex n) (Fv E w.1)) : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (SemilocalCompletion v) :=
  of fun a b => conjugatePlacePair w (γ.val a b) (cW w ((γ⁻¹).val (sw b) (sw a)))
def splitInv (hs : Split v) (w : Ov v) (γ : GL (OddUnitaryIndex n) (Fv E w.1)) : LocalOddUnitary n v := mkU oddFormMatrix_mul_self (splitM w γ) (by
  refine herm_ext w (by simp [conjTranspose_mul, oddFormMatrix_conjTranspose, Matrix.mul_assoc]) oddFormMatrix_conjTranspose ?_
  let _ : StarRing (Fv E w.1) := starRingOfComm
  have e1 : (splitM w γ).map (evO w) = γ.val := Matrix.ext fun a b => evalAt_conjugatePlacePair hs _ _ _
  have e2 : (splitM w γ)ᴴ.map (evO w) = OddFormMatrix n _ * (γ⁻¹).val * OddFormMatrix n _ := Matrix.ext fun a b => by
    rw [oddFormMatrix_mul_mul_apply, map_apply, conjTranspose_apply, evalAt_star_eq_completionConjInv, splitM, of_apply, evalAt_conjPlace_conjugatePlacePair hs, completionConj_leftInverse]
  rw [Matrix.map_mul, Matrix.map_mul, e1, e2, oddFormMatrix_map, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc γ.val, oddFormMatrix_mul_self, Matrix.mul_one, γ.mul_inv, Matrix.one_mul])
theorem placeComponent_splitInv (hs : Split v) (w : Ov v) (γ : GL (OddUnitaryIndex n) (Fv E w.1)) : gw w (splitInv hs w γ).1 = γ :=
  Units.ext (Matrix.ext fun a b => evalAt_conjugatePlacePair hs _ _ _)
def splitPlaceGLEquiv (hs : Split v) (w : Ov v) : LocalOddUnitary n v ≃ₜ* GL (Fin (2 * n + 1)) (Fv E w.1) where
  toFun := toGL w
  invFun γ := splitInv hs w ((glReindexEquiv (ixE n)).symm γ)
  left_inv g := toGL_inj w (by rw [toGL_eq, placeComponent_splitInv]; exact (glReindexEquiv (ixE n)).apply_symm_apply _)
  right_inv γ := by rw [toGL_eq, placeComponent_splitInv]; exact (glReindexEquiv (ixE n)).apply_symm_apply _
  map_mul' := map_mul _
  continuous_toFun := toGL_cont w
  continuous_invFun := Continuous.comp (g := splitInv hs w) (continuous_unitaryGroupOfForm_of_matrix oddFormMatrix_mul_self (continuous_matrix fun a b =>
    continuous_conjugatePlacePair hs w (gl_entry_cont a b) ((continuous_completionConj w).comp (gl_inv_entry_cont _ _)))) (glReindexEquiv (ixE n)).symm.continuous
@[simp] theorem splitPlaceGLEquiv_apply (hs : Split v) (w : Ov v) (g : LocalOddUnitary n v) : splitPlaceGLEquiv hs w g = toGL w g := rfl
theorem toGL_surj (hs : Split v) (w : Ov v) : Function.Surjective (toGL (n := n) w) := (splitPlaceGLEquiv hs w).surjective
theorem toGL_symm (hs : Split v) (w : Ov v) (γ) : toGL (n := n) w ((splitPlaceGLEquiv hs w).symm γ) = γ :=
  (splitPlaceGLEquiv hs w).apply_symm_apply γ
def nonsplitGLEquiv (ι : Type) [Fintype ι] [DecidableEq ι] (h : ¬ Split v) (w : Ov v) : GL ι (SemilocalCompletion v) ≃ₜ* GL ι (Fv E w.1) where
  toFun := gw w
  invFun := GeneralLinearGroup.map (avE h w).symm.toRingHom
  left_inv g := Units.ext (Matrix.ext fun a b => (avE h w).symm_apply_apply _)
  right_inv g := Units.ext (Matrix.ext fun a b => (avE h w).apply_symm_apply _)
  map_mul' := map_mul _
  continuous_toFun := continuous_semilocalGLComponent w
  continuous_invFun := glMap_cont (continuous_nonsplitEquiv_symm h w)
theorem toGL_closedEmb (w : Ov v) : IsClosedEmbedding (toGL (n := n) w) := by
  by_cases h : Split v
  · exact (splitPlaceGLEquiv h w).toHomeomorph.isClosedEmbedding
  · exact (glReindexEquiv (ixE n)).toHomeomorph.isClosedEmbedding.comp
      ((nonsplitGLEquiv _ h w).toHomeomorph.isClosedEmbedding.comp isClosedEmbedding_unitaryGroup_val)
end UnitaryLift
