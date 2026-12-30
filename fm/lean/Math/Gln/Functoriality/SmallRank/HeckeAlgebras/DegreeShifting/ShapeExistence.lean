import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.SiegelParabolic
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.ClassFieldTheory.AdmissibleCharacters.Places
section
open CharactersWithLocalConditions LocalLiftingRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology.LevelShapeExistence
variable {F : Fld} [NumberField F] {w : Pl F}

theorem mem_par {a : ℕ} {b : Fin a → ℕ} {g : TameTaylorWilesSystems.Gv w a} : g ∈ TameTaylorWilesSystems.Par w b ↔
    (∀ i j, Valued.v (g.val i j) ≤ 1 ∧ Valued.v (g⁻¹.val i j) ≤ 1) ∧
      ∀ i j, b j < b i → Valued.v (g.val i j) < 1 := by
  rw [TameTaylorWilesSystems.ParahoricHeckeTheory.par_eq]; exact TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb'

theorem add_lt {a b : Fv w} (ha : Valued.v a < 1) (hb : Valued.v b < 1) : Valued.v (a + b) < 1 :=
  Valuation.map_add_lt _ ha hb
theorem sub_lt {a b : Fv w} (ha : Valued.v a < 1) (hb : Valued.v b < 1) : Valued.v (a - b) < 1 :=
  Valuation.map_sub_lt _ ha hb
theorem mul_lt {a b : Fv w} (ha : Valued.v a ≤ 1) (hb : Valued.v b < 1) : Valued.v (a * b) < 1 := by
  rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) hb
theorem lt_mul {a b : Fv w} (ha : Valued.v a < 1) (hb : Valued.v b ≤ 1) : Valued.v (a * b) < 1 := by
  rw [mul_comm]; exact mul_lt hb ha
theorem mul_le {a b : Fv w} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1) : Valued.v (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' ha hb
theorem sub_le {a b : Fv w} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1) : Valued.v (a - b) ≤ 1 :=
  (Valued.v).map_sub_le ha hb
theorem add_le {a b : Fv w} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1) : Valued.v (a + b) ≤ 1 :=
  Valuation.map_add_le _ ha hb

theorem near_mul {a b c d : Fv w} (h1 : Valued.v (a - c) < 1) (h2 : Valued.v (b - d) < 1)
    (hb : Valued.v b ≤ 1) (hc : Valued.v c ≤ 1) : Valued.v (a * b - c * d) < 1 := by
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
  exact add_lt (lt_mul h1 hb) (mul_lt hc h2)

theorem det_near {A E : Matrix (Fin 2) (Fin 2) (Fv w)} (hA : ∀ i j, Valued.v (A i j) ≤ 1)
    (hE : ∀ i j, Valued.v (E i j) < 1) : Valued.v ((A + E).det - A.det) < 1 := by
  rw [det_fin_two, det_fin_two]
  simp only [Matrix.add_apply]
  rw [show (A 0 0 + E 0 0) * (A 1 1 + E 1 1) - (A 0 1 + E 0 1) * (A 1 0 + E 1 0) - (A 0 0 * A 1 1 - A 0 1 * A 1 0) =
    A 0 0 * E 1 1 + E 0 0 * (A 1 1 + E 1 1) - A 0 1 * E 1 0 - E 0 1 * (A 1 0 + E 1 0) by ring]
  have h : ∀ i j, Valued.v (A i j + E i j) ≤ 1 := fun i j => add_le (hA i j) (hE i j).le
  exact sub_lt (sub_lt (add_lt (mul_lt (hA _ _) (hE _ _)) (lt_mul (hE _ _) (h _ _))) (mul_lt (hA _ _) (hE _ _)))
    (lt_mul (hE _ _) (h _ _))

theorem det_le {A : Matrix (Fin 2) (Fin 2) (Fv w)} (hA : ∀ i j, Valued.v (A i j) ≤ 1) : Valued.v A.det ≤ 1 := by
  rw [det_fin_two]; exact sub_le (mul_le (hA _ _) (hA _ _)) (mul_le (hA _ _) (hA _ _))

theorem mat_le {A B : Matrix (Fin 2) (Fin 2) (Fv w)} (hA : ∀ i j, Valued.v (A i j) ≤ 1)
    (hB : ∀ i j, Valued.v (B i j) ≤ 1) (i j) : Valued.v ((A * B) i j) ≤ 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]; exact add_le (mul_le (hA _ _) (hB _ _)) (mul_le (hA _ _) (hB _ _))
theorem mat_lt {A B : Matrix (Fin 2) (Fin 2) (Fv w)} (hA : ∀ i j, Valued.v (A i j) ≤ 1)
    (hB : ∀ i j, Valued.v (B i j) < 1) (i j) : Valued.v ((A * B) i j) < 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]; exact add_lt (mul_lt (hA _ _) (hB _ _)) (mul_lt (hA _ _) (hB _ _))
theorem lt_mat {A B : Matrix (Fin 2) (Fin 2) (Fv w)} (hA : ∀ i j, Valued.v (A i j) < 1)
    (hB : ∀ i j, Valued.v (B i j) ≤ 1) (i j) : Valued.v ((A * B) i j) < 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]; exact add_lt (lt_mul (hA _ _) (hB _ _)) (lt_mul (hA _ _) (hB _ _))

theorem upperLeftBlock_mul₄ {A : Type} [CommRing A] (x y : Matrix (Fin 4) (Fin 4) A) :
    ulB (x * y) = ulB x * ulB y + upperRightBlock₂ x * lowerLeftBlock y := by
  ext i j
  simp only [ulB, upperRightBlock₂, lowerLeftBlock, Matrix.add_apply, Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fin.sum_univ_add (a := 2) (b := 2) _
theorem lowerRightBlock_mul₃ {A : Type} [CommRing A] (x y : Matrix (Fin 4) (Fin 4) A) :
    lowerRightBlock₂ (x * y) = lowerRightBlock₂ x * lowerRightBlock₂ y + lowerLeftBlock x * upperRightBlock₂ y := by
  ext i j
  simp only [lowerRightBlock₂, upperRightBlock₂, lowerLeftBlock, Matrix.add_apply, Matrix.mul_apply, Matrix.submatrix_apply]
  rw [add_comm]
  exact Fin.sum_univ_add (a := 2) (b := 2) _
theorem upperLeftBlock_one₄ {A : Type} [CommRing A] : ulB (1 : Matrix (Fin 4) (Fin 4) A) = 1 := by
  ext i j; simp [ulB, Matrix.one_apply, Fin.ext_iff]
theorem lowerRightBlock_one₂ {A : Type} [CommRing A] : lowerRightBlock₂ (1 : Matrix (Fin 4) (Fin 4) A) = 1 := by
  ext i j; simp [lowerRightBlock₂, Matrix.one_apply, Fin.ext_iff]

theorem valued_entry_le_one_of_mem_siegelParahoric {g : TameTaylorWilesSystems.Gv w 4} (h : g ∈ sgP w) (i j) : Valued.v (g.val i j) ≤ 1 := ((mem_par.1 h).1 i j).1
theorem valuation_llB_lt_one_of_mem_sgP {g : TameTaylorWilesSystems.Gv w 4} (h : g ∈ sgP w) (i j) : Valued.v (lowerLeftBlock g.val i j) < 1 := by
  refine (mem_par.1 h).2 _ _ ?_
  fin_cases i <;> fin_cases j <;> simp

theorem valued_det_upperLeft_mul_sub_lt_one {x y : TameTaylorWilesSystems.Gv w 4} (hx : x ∈ sgP w) (hy : y ∈ sgP w) :
    Valued.v ((ulB (x * y).val).det - (ulB x.val).det * (ulB y.val).det) < 1 := by
  rw [Units.val_mul, upperLeftBlock_mul₄, ← det_mul]
  exact det_near (mat_le (fun i j => valued_entry_le_one_of_mem_siegelParahoric hx _ _) fun i j => valued_entry_le_one_of_mem_siegelParahoric hy _ _)
    (mat_lt (fun i j => valued_entry_le_one_of_mem_siegelParahoric hx _ _) (valuation_llB_lt_one_of_mem_sgP hy))
theorem valued_det_lowerRight_mul_sub_lt_one {x y : TameTaylorWilesSystems.Gv w 4} (hx : x ∈ sgP w) (hy : y ∈ sgP w) :
    Valued.v ((lowerRightBlock₂ (x * y).val).det - (lowerRightBlock₂ x.val).det * (lowerRightBlock₂ y.val).det) < 1 := by
  rw [Units.val_mul, lowerRightBlock_mul₃, ← det_mul]
  exact det_near (mat_le (fun i j => valued_entry_le_one_of_mem_siegelParahoric hx _ _) fun i j => valued_entry_le_one_of_mem_siegelParahoric hy _ _)
    (lt_mat (valuation_llB_lt_one_of_mem_sgP hx) fun i j => valued_entry_le_one_of_mem_siegelParahoric hy _ _)
theorem valued_det_upperLeft_le_one {g : TameTaylorWilesSystems.Gv w 4} (h : g ∈ sgP w) : Valued.v (ulB g.val).det ≤ 1 := det_le fun _ _ => valued_entry_le_one_of_mem_siegelParahoric h _ _
theorem valued_det_lowerRight_le_one {g : TameTaylorWilesSystems.Gv w 4} (h : g ∈ sgP w) : Valued.v (lowerRightBlock₂ g.val).det ≤ 1 := det_le fun _ _ => valued_entry_le_one_of_mem_siegelParahoric h _ _

def residualKernelSubgroup (P : Subgroup (TameTaylorWilesSystems.Gv w 4)) (d : TameTaylorWilesSystems.Gv w 4 → Fv w) (h1 : d 1 = 1) (hle : ∀ g ∈ P, Valued.v (d g) ≤ 1)
    (hn : ∀ x ∈ P, ∀ y ∈ P, Valued.v (d (x * y) - d x * d y) < 1) : Subgroup (TameTaylorWilesSystems.Gv w 4) where
  carrier := {g | g ∈ P ∧ Valued.v (d g - 1) < 1}
  mul_mem' := fun {x y} hx hy => ⟨P.mul_mem hx.1 hy.1, by
    rw [show d (x * y) - 1 = (d (x * y) - d x * d y) + (d x * d y - 1 * 1) by ring]
    exact add_lt (hn _ hx.1 _ hy.1) (near_mul hx.2 hy.2 (hle _ hy.1) (by simp))⟩
  one_mem' := ⟨P.one_mem, by simp [h1]⟩
  inv_mem' := fun {x} hx => ⟨P.inv_mem hx.1, by
    have e := hn _ hx.1 _ (P.inv_mem hx.1)
    rw [mul_inv_cancel, h1] at e
    rw [show d x⁻¹ - 1 = (1 - d x * d x⁻¹) * (-1) - (d x - 1) * d x⁻¹ by ring]
    exact sub_lt (lt_mul e (by simp)) (lt_mul hx.2 (hle _ (P.inv_mem hx.1)))⟩

def upperLeftDetKernelSubgroup (w : Pl F) : Subgroup (TameTaylorWilesSystems.Gv w 4) :=
  residualKernelSubgroup (sgP w) (fun g => (ulB g.val).det) (by simp [upperLeftBlock_one₄]) (fun _ => valued_det_upperLeft_le_one) (fun _ hx _ hy => valued_det_upperLeft_mul_sub_lt_one hx hy) ⊓
  residualKernelSubgroup (sgP w) (fun g => (lowerRightBlock₂ g.val).det) (by simp [lowerRightBlock_one₂]) (fun _ => valued_det_lowerRight_le_one) (fun _ hx _ hy => valued_det_lowerRight_mul_sub_lt_one hx hy)
theorem isXLev_upperLeftDetKernelSubgroup (w : Pl F) : IsXLev w (upperLeftDetKernelSubgroup w) := fun g =>
  ⟨fun h => ⟨h.1.1, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩⟩
end ArithmeticGroupCohomology.LevelShapeExistence
end
end
section
open CharactersWithLocalConditions LocalLiftingRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology.LevelShapeExistence
variable {F : Fld} [NumberField F] {w : Pl F}

theorem v_near_one {x : Fv w} (h : Valued.v (x - 1) < 1) : Valued.v x = 1 := by
  have := Valuation.map_one_add_of_lt (Valued.v) h
  rwa [add_sub_cancel] at this

theorem tame_eq {A : Type} [CommRing A] {χ : Fv w → A} (h : TameTaylorWilesSystems.IsTameChar w χ) {x y : Fv w} (hx : Valued.v x = 1)
    (hxy : Valued.v (y - x) < 1) : χ y = χ x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have h1 : Valued.v (y / x - 1) < 1 := by
    rw [show y / x - 1 = (y - x) / x by field_simp, map_div₀, hx, div_one]
    exact hxy
  have e : y = x * (y / x) := by field_simp
  rw [e, h.2.1 _ _ hx (v_near_one h1), h.2.2 _ h1, mul_one]

theorem tame_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {χ : Fv w → A} (h : TameTaylorWilesSystems.IsTameChar w χ) :
    TameTaylorWilesSystems.IsTameChar w fun y => f (χ y) :=
  ⟨by simp [h.1], fun x y hx hy => by simp [h.2.1 x y hx hy], fun x hx => by simp [h.2.2 x hx]⟩
theorem tame_mul {A : Type} [CommRing A] {χ χ' : Fv w → A} (h : TameTaylorWilesSystems.IsTameChar w χ) (h' : TameTaylorWilesSystems.IsTameChar w χ') :
    TameTaylorWilesSystems.IsTameChar w fun y => χ y * χ' y :=
  ⟨by simp [h.1, h'.1], fun x y hx hy => by beta_reduce; rw [h.2.1 x y hx hy, h'.2.1 x y hx hy]; ring,
    fun x hx => by simp [h.2.2 x hx, h'.2.2 x hx]⟩
theorem tame_inv {A : Type} [CommRing A] {χ : Fv w → A} (h : TameTaylorWilesSystems.IsTameChar w χ) : TameTaylorWilesSystems.IsTameChar w fun y => χ y⁻¹ := by
  refine ⟨by simp [h.1], fun x y hx hy => ?_, fun x hx => ?_⟩
  · beta_reduce; rw [mul_inv]; exact h.2.1 _ _ (by simp [hx]) (by simp [hy])
  · have hv := v_near_one hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hv
    refine (tame_eq h (x := 1) (by simp) ?_).trans h.1
    rw [show x⁻¹ - 1 = -((x - 1) / x) by field_simp; ring, Valuation.map_neg, map_div₀, hv, div_one]
    exact hx
theorem tame_rc {A : Type} [CommRing A] (θ : LocalGlobalTorsion.RC F A) (hθ : ∀ y, Valued.v (y - 1) < 1 → θ.loc w y = 1) :
    TameTaylorWilesSystems.IsTameChar w fun y => ((θ.loc w y : Aˣ) : A) := by
  have h0 : ∀ {y : Fv w}, Valued.v y = 1 → y ≠ 0 := fun {y} h e => by simp [e] at h
  exact ⟨by simp [LocalGlobalTorsion.T.IwahoriTameCharacter₂.loc_one], fun x y hx hy => by
    beta_reduce; rw [LocalGlobalTorsion.T.IwahoriTameCharacter₂.loc_mul θ w (h0 hx) (h0 hy)]; simp, fun x hx => by simp [hθ x hx]⟩

theorem valued_det_upperLeft_eq_one {g : TameTaylorWilesSystems.Gv w 4} (h : g ∈ sgP w) : Valued.v (ulB g.val).det = 1 := by
  have hi := (sgP w).inv_mem h
  have e := valued_det_upperLeft_mul_sub_lt_one h hi
  rw [mul_inv_cancel, Units.val_one, upperLeftBlock_one₄, det_one, Valuation.map_sub_swap] at e
  have e1 := v_near_one e
  rw [map_mul] at e1
  refine le_antisymm (valued_det_upperLeft_le_one h) ?_
  calc (1 : WithZero (Multiplicative ℤ)) = _ := e1.symm
    _ ≤ _ := mul_le_of_le_one_right' (valued_det_upperLeft_le_one hi)
theorem tameChar_det_upperLeft_mul {A : Type} [CommRing A] {χ : Fv w → A} (h : TameTaylorWilesSystems.IsTameChar w χ) {x y : TameTaylorWilesSystems.Gv w 4} (hx : x ∈ sgP w)
    (hy : y ∈ sgP w) : χ (ulB (x * y).val).det = χ (ulB x.val).det * χ (ulB y.val).det := by
  rw [tame_eq h (x := (ulB x.val).det * (ulB y.val).det) (by rw [map_mul, valued_det_upperLeft_eq_one hx, valued_det_upperLeft_eq_one hy, one_mul]) (valued_det_upperLeft_mul_sub_lt_one hx hy),
    h.2.1 _ _ (valued_det_upperLeft_eq_one hx) (valued_det_upperLeft_eq_one hy)]

theorem c1_lt {g : TameTaylorWilesSystems.Gv w 4} (h : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin 4) 1) (i j) : Valued.v ((g.val - 1) i j) < 1 := by
  rw [← TameTaylorWilesSystems.UnitaryFormTowers.norm_lt_one_iff_valued_lt_one₂]
  refine lt_of_le_of_lt (h.1 i j) ?_
  rw [pow_one]
  exact inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w)
theorem mem_maximalCompact_of_principalCongruence {g : TameTaylorWilesSystems.Gv w 4} (h : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin 4) 1) : g ∈ TameTaylorWilesSystems.Kx w 4 := TameTaylorWilesSystems.UnitaryFormTowers.principalCongruenceSubgroupGL_le_Kx 1 h
theorem mem_siegelParahoric_of_principalCongruence {g : TameTaylorWilesSystems.Gv w 4} (h : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin 4) 1) : g ∈ sgP w := by
  have hk := TameTaylorWilesSystems.UnitaryFormTowers.mem_maximalCompact_iff₃.1 (mem_maximalCompact_of_principalCongruence h)
  refine mem_par.2 ⟨fun i j => ⟨hk.1 i j, hk.2 i j⟩, fun i j hij => ?_⟩
  have hne : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
  have := c1_lt h i j
  rwa [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] at this
theorem one_le2 (i j : Fin 2) : Valued.v ((1 : Matrix (Fin 2) (Fin 2) (Fv w)) i j) ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp
theorem upperLeftBlock_eq_one_add {A : Type} [CommRing A] (x : Matrix (Fin 4) (Fin 4) A) : ulB x = 1 + ulB (x - 1) := by
  rw [← upperLeftBlock_one₄]; ext i j; simp [ulB]
theorem lowerRightBlock_eq_one_add {A : Type} [CommRing A] (x : Matrix (Fin 4) (Fin 4) A) : lowerRightBlock₂ x = 1 + lowerRightBlock₂ (x - 1) := by
  rw [← lowerRightBlock_one₂]; ext i j; simp only [lowerRightBlock₂, Matrix.add_apply, Matrix.submatrix_apply, Matrix.sub_apply]; ring
theorem valued_det_upperLeft_sub_one_lt_one {g : TameTaylorWilesSystems.Gv w 4} (h : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin 4) 1) : Valued.v (((ulB g.val).det : Fv w) - 1) < 1 := by
  have := det_near (A := 1) (E := ulB (g.val - 1)) one_le2 (fun i j => by
    rw [ulB, Matrix.submatrix_apply]; exact c1_lt h _ _)
  rwa [← upperLeftBlock_eq_one_add, det_one] at this
theorem valued_det_lowerRight_sub_one_lt_one {g : TameTaylorWilesSystems.Gv w 4} (h : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin 4) 1) : Valued.v (((lowerRightBlock₂ g.val).det : Fv w) - 1) < 1 := by
  have := det_near (A := 1) (E := lowerRightBlock₂ (g.val - 1)) one_le2 (fun i j => by
    rw [lowerRightBlock₂, Matrix.submatrix_apply]; exact c1_lt h _ _)
  rwa [← lowerRightBlock_eq_one_add, det_one] at this
theorem isOpen_upperLeftDetKernelSubgroup (w : Pl F) : IsOpen (upperLeftDetKernelSubgroup w : Set (TameTaylorWilesSystems.Gv w 4)) :=
  Subgroup.isOpen_mono (H₁ := SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin 4) 1)
    (fun g h => ⟨⟨mem_siegelParahoric_of_principalCongruence h, valued_det_upperLeft_sub_one_lt_one h⟩, mem_siegelParahoric_of_principalCongruence h, valued_det_lowerRight_sub_one_lt_one h⟩) (SymplecticTransfer.principalCongruenceSubgroupGL_open 1)
theorem upperLeftDetKernelSubgroup_le_maximalCompact (w : Pl F) : upperLeftDetKernelSubgroup w ≤ TameTaylorWilesSystems.Kx w 4 := fun g h => TameTaylorWilesSystems.UnitaryFormTowers.parahoric_le_integral _ h.1.1

theorem iwahori_ne_maximalCompact (w : Pl F) : TameTaylorWilesSystems.IwahoriSubgroup₃ w 4 ≠ TameTaylorWilesSystems.Kx w 4 := by
  intro e
  let t : TameTaylorWilesSystems.Gv w 4 := ⟨transvection 1 0 1, transvection 1 0 (-1), by
    rw [transvection_mul_transvection_same _ _ (by decide)]; simp, by
    rw [transvection_mul_transvection_same _ _ (by decide)]; simp⟩
  have hle : ∀ (c : Fv w), Valued.v c ≤ 1 → ∀ i j : Fin 4, Valued.v ((transvection (1 : Fin 4) 0 c) i j) ≤ 1 := fun c hc i j => by
    simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    refine add_le ?_ ?_ <;> split_ifs <;> simp [hc]
  have ht : t ∈ TameTaylorWilesSystems.Kx w 4 := TameTaylorWilesSystems.UnitaryFormTowers.mem_maximalCompact_iff₃.2 ⟨hle 1 (by simp), hle (-1) (by simp)⟩
  rw [← e] at ht
  have := (mem_par.1 ht).2 1 0 (by simp)
  simp [t, transvection] at this
end ArithmeticGroupCohomology.LevelShapeExistence
end
end
section
open CharactersWithLocalConditions LocalLiftingRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology.LevelShapeExistence
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLCohomologyData F E q N m Λ}

theorem cc (w : Pl F) : cP (E := F) (cP (E := F) w) = w := AutomorphyLiftingStatement.cPl_cPl w
theorem w0_spl (h : U.Ok) : cP (E := F) U.w₀ ≠ U.w₀ := (h.spl _ h.w0.1).2
theorem w0_B (h : U.Ok) : U.w₀ ∈ U.B := h.sub.2.2.1 h.w0.1
theorem y_w0 (h : U.Ok) : U.w₀ ∉ U.Y := fun e => (h.cj U.Y (by simp) _ e).2.2 h.w0.1
theorem r_w0 (h : U.Ok) : U.w₀ ∉ U.Rs := fun e => (h.cj U.Rs (by simp) _ e).2.2 h.w0.1
theorem x_w0 (h : U.Ok) : U.w₀ ∉ U.Xs := fun e => Finset.disjoint_left.1 h.sub.2.2.2.1 e (w0_B h)
theorem y_c0 (h : U.Ok) : cP (E := F) U.w₀ ∉ U.Y := fun e => y_w0 h (cc U.w₀ ▸ (h.cj U.Y (by simp) _ e).1)
theorem r_c0 (h : U.Ok) : cP (E := F) U.w₀ ∉ U.Rs := fun e => r_w0 h (cc U.w₀ ▸ (h.cj U.Rs (by simp) _ e).1)
theorem x_c0 (h : U.Ok) : cP (E := F) U.w₀ ∉ U.Xs := fun e => x_w0 h (cc U.w₀ ▸ (h.cj U.Xs (by simp) _ e).1)
theorem y_ne (h : U.Ok) {w : Pl F} (hw : w ∈ U.Y) : w ≠ U.w₀ ∧ w ≠ cP (E := F) U.w₀ :=
  ⟨fun e => y_w0 h (e ▸ hw), fun e => y_c0 h (e ▸ hw)⟩
theorem r_ne (h : U.Ok) {w : Pl F} (hw : w ∈ U.Rs) : w ≠ U.w₀ ∧ w ≠ cP (E := F) U.w₀ :=
  ⟨fun e => r_w0 h (e ▸ hw), fun e => r_c0 h (e ▸ hw)⟩
theorem x_ne (h : U.Ok) {w : Pl F} (hw : w ∈ U.Xs) : w ≠ U.w₀ ∧ w ≠ cP (E := F) U.w₀ :=
  ⟨fun e => x_w0 h (e ▸ hw), fun e => x_c0 h (e ▸ hw)⟩
theorem mem_auxiliaryPlaces_iff {w : Pl F} : w ∈ U.Zs ↔ (w ∈ U.Rs ∧ w ∉ U.Y) ∨ w ∈ U.Xs ∨ w = U.w₀ ∨ w = cP (E := F) U.w₀ := by
  simp [PGLCohomologyData.Zs]; tauto
theorem not_mem_auxiliaryPlaces_of_mem (h : U.Ok) {w : Pl F} (hw : w ∈ U.Y) : w ∉ U.Zs := by
  rw [mem_auxiliaryPlaces_iff]
  rintro (e | e | e | e)
  · exact e.2 hw
  · exact Finset.disjoint_left.1 h.sub.2.2.2.1 e (h.sub.2.1 hw)
  · exact (y_ne h hw).1 e
  · exact (y_ne h hw).2 e

def J1 (U : PGLCohomologyData F E q N m Λ) (w : Pl F) : Subgroup (TameTaylorWilesSystems.Gv w 4) :=
  if w ∈ U.Y then TameTaylorWilesSystems.IwahoriSubgroup₃ w 4 else if w ∈ U.Rs then sgP w else if w ∈ U.Xs then upperLeftDetKernelSubgroup w else TameTaylorWilesSystems.Kx w 4
def UpdatedLevelFamily (U : PGLCohomologyData F E q N m Λ) (J₀ : Subgroup (TameTaylorWilesSystems.Gv U.w₀ 4)) (w : Pl F) : Subgroup (TameTaylorWilesSystems.Gv w 4) :=
  Function.update (Function.update (J1 U) (cP (E := F) U.w₀) (TameTaylorWilesSystems.Kx _ 4)) U.w₀ J₀ w
theorem updatedLevelFamily_of_ne (J₀) {w : Pl F} (h1 : w ≠ U.w₀) (h2 : w ≠ cP (E := F) U.w₀) : UpdatedLevelFamily U J₀ w = J1 U w := by
  simp [UpdatedLevelFamily, Function.update_of_ne h1, Function.update_of_ne h2]
theorem updatedLevelFamily_self (J₀) : UpdatedLevelFamily U J₀ U.w₀ = J₀ := by simp [UpdatedLevelFamily]
theorem updatedLevelFamily_conjPlace (h : U.Ok) (J₀) : UpdatedLevelFamily U J₀ (cP (E := F) U.w₀) = TameTaylorWilesSystems.Kx _ 4 := by
  simp [UpdatedLevelFamily, Function.update_of_ne (w0_spl h)]
theorem j1_op (w : Pl F) : IsOpen (J1 U w : Set (TameTaylorWilesSystems.Gv w 4)) ∧ J1 U w ≤ TameTaylorWilesSystems.Kx w 4 := by
  unfold J1
  split_ifs
  · exact ⟨TameTaylorWilesSystems.A2.par_open _, TameTaylorWilesSystems.UnitaryFormTowers.parahoric_le_integral _⟩
  · exact ⟨TameTaylorWilesSystems.A2.par_open _, TameTaylorWilesSystems.UnitaryFormTowers.parahoric_le_integral _⟩
  · exact ⟨isOpen_upperLeftDetKernelSubgroup w, upperLeftDetKernelSubgroup_le_maximalCompact w⟩
  · exact ⟨TameTaylorWilesSystems.A2.par_open _, le_rfl⟩

theorem lev_of (h : U.Ok) (J₀ lam) (hF : FintzenShinPair U.w₀ l m J₀ lam) : ∃ J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4), J U.w₀ = J₀ ∧
    (∀ w ∉ U.Y ∪ U.Zs, J w = TameTaylorWilesSystems.Kx w 4) ∧ (∀ w, IsOpen (J w : Set (TameTaylorWilesSystems.Gv w 4)) ∧ J w ≤ TameTaylorWilesSystems.Kx w 4) ∧
    ((∃ lam, FintzenShinPair U.w₀ l m (J U.w₀) lam) → U.Lev J) := by
  have ho : ∀ w ∉ U.Y ∪ U.Zs, w ≠ U.w₀ ∧ w ≠ cP (E := F) U.w₀ ∧ w ∉ U.Y ∧ (w ∈ U.Rs → False) ∧ w ∉ U.Xs := fun w hw => by
    simp only [Finset.mem_union, not_or, mem_auxiliaryPlaces_iff, not_and, not_not] at hw
    exact ⟨hw.2.2.2.1, hw.2.2.2.2, hw.1, fun e => hw.1 (hw.2.1 e), hw.2.2.1⟩
  refine ⟨UpdatedLevelFamily U J₀, updatedLevelFamily_self J₀, fun w hw => ?_, fun w => ?_, fun hl => ⟨hl, updatedLevelFamily_conjPlace h J₀, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := ho w hw
    rw [updatedLevelFamily_of_ne J₀ h1 h2, J1, if_neg h3, if_neg h4, if_neg h5]
  · by_cases h1 : w = U.w₀
    · subst h1; rw [updatedLevelFamily_self]; exact ⟨hF.fs.op.1, hF.fs.op.2.1⟩
    by_cases h2 : w = cP (E := F) U.w₀
    · subst h2; rw [updatedLevelFamily_conjPlace h]; exact ⟨TameTaylorWilesSystems.A2.par_open _, le_rfl⟩
    rw [updatedLevelFamily_of_ne J₀ h1 h2]; exact j1_op w
  · rw [updatedLevelFamily_of_ne J₀ (y_ne h hw).1 (y_ne h hw).2, J1, if_pos hw]
  · have hw' := Finset.mem_sdiff.1 hw
    rw [updatedLevelFamily_of_ne J₀ (r_ne h hw'.1).1 (r_ne h hw'.1).2, J1, if_neg hw'.2, if_pos hw'.1]
  · have hr : w ∉ U.Rs := fun e => Finset.disjoint_left.1 h.sub.2.2.2.2 hw e
    have hy : w ∉ U.Y := fun e => Finset.disjoint_left.1 h.sub.2.2.2.1 hw (h.sub.2.1 e)
    rw [updatedLevelFamily_of_ne J₀ (x_ne h hw).1 (x_ne h hw).2, J1, if_neg hy, if_neg hr, if_pos hw]
    exact isXLev_upperLeftDetKernelSubgroup w
  · obtain ⟨h1, h2, h3, h4, h5⟩ := ho w hw
    rw [updatedLevelFamily_of_ne J₀ h1 h2, J1, if_neg h3, if_neg h4, if_neg h5]

def κ₀ (J₀ : Subgroup (TameTaylorWilesSystems.Gv U.w₀ 4)) (lam : J₀ →* Multiplicative (ZMod (l ^ m))) (g : TameTaylorWilesSystems.Gv U.w₀ 4) : Aco E q N m :=
  if h : g ∈ J₀ then AdjoinRoot.root _ ^ (Multiplicative.toAdd (lam ⟨g, h⟩)).val else 1
def κ₁ (U : PGLCohomologyData F E q N m Λ) (w : Pl F) (g : TameTaylorWilesSystems.Gv w 4) : Aco E q N m :=
  if w ∈ U.Y then U.ch w 0 (g.val 0 0) * U.ch w 1 (g.val 1 1) else if w ∈ U.Rs then
    AdjoinRoot.of _ (algebraMap _ _ (U.θ.loc w (ulB g.val).det : OE E)) else 1
def κf (U : PGLCohomologyData F E q N m Λ) (J₀ : Subgroup (TameTaylorWilesSystems.Gv U.w₀ 4)) (lam : J₀ →* Multiplicative (ZMod (l ^ m))) (w : Pl F) : TameTaylorWilesSystems.Gv w 4 → Aco E q N m :=
  Function.update (Function.update (κ₁ U) (cP (E := F) U.w₀) 1) U.w₀ (κ₀ J₀ lam) w
theorem kf_o (J₀ lam) {w : Pl F} (h1 : w ≠ U.w₀) (h2 : w ≠ cP (E := F) U.w₀) : κf U J₀ lam w = κ₁ U w := by
  simp [κf, Function.update_of_ne h1, Function.update_of_ne h2]

theorem kap_of (h : U.Ok) (J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)) (lam : J U.w₀ →* Multiplicative (ZMod (l ^ m))) :
    ∃ κ, U.Kap J lam κ := by
  refine ⟨κf U (J U.w₀) lam, fun u => ?_, ?_, fun w hw g => ?_, fun w hw g => ?_, fun w hw => ?_⟩
  · simp [κf, κ₀]
  · simp [κf, Function.update_of_ne (w0_spl h)]
  · rw [kf_o _ _ (y_ne h hw).1 (y_ne h hw).2, κ₁, if_pos hw]
  · have hw' := Finset.mem_sdiff.1 hw
    rw [kf_o _ _ (r_ne h hw'.1).1 (r_ne h hw'.1).2, κ₁, if_neg hw'.2, if_pos hw'.1]
  · have hr : w ∉ U.Rs := fun e => Finset.disjoint_left.1 h.sub.2.2.2.2 hw e
    have hy : w ∉ U.Y := fun e => Finset.disjoint_left.1 h.sub.2.2.2.1 hw (h.sub.2.1 e)
    rw [kf_o _ _ (x_ne h hw).1 (x_ne h hw).2]
    funext g
    rw [κ₁, if_neg hy, if_neg hr]; rfl
end ArithmeticGroupCohomology.LevelShapeExistence
end
end
section
open CharactersWithLocalConditions LocalLiftingRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology.LevelShapeExistence
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLCohomologyData F E q N m Λ}
variable {J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)} {lam : J U.w₀ →* Multiplicative (ZMod (l ^ m))}
  {κ : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 → Aco E q N m}

theorem root_pow : (AdjoinRoot.root _ : Aco E q N m) ^ (l ^ m) = 1 := by
  have h := AdjoinRoot.eval₂_root (∑ i ∈ Finset.range (l ^ m), Polynomial.X ^ i : Polynomial (PolarisedDeformation.DiamondGroupRing E q N))
  have h' : ∑ i ∈ Finset.range (l ^ m), (AdjoinRoot.root _ : Aco E q N m) ^ i = 0 := by
    simpa [Polynomial.eval₂_finsetSum] using h
  have e := mul_geom_sum (AdjoinRoot.root _ : Aco E q N m) (l ^ m)
  rw [h', mul_zero] at e
  exact (sub_eq_zero.1 e.symm)

theorem isTameChar_algebraMap_loc (h : U.Ok) (w : Pl F) : TameTaylorWilesSystems.IsTameChar w fun y => (algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E q N) (U.θ.loc w y : OE E)) :=
  tame_map (algebraMap _ _) (tame_rc U.θ (h.the.1 w))
theorem isTameChar_ch₂ (h : U.Ok) {w : Pl F} (hw : w ∈ U.Y) (i : Fin 2) : TameTaylorWilesSystems.IsTameChar w (U.ch w i) := by
  have hc := h.tm.1 w hw
  have hθ := isTameChar_algebraMap_loc h w
  fin_cases i
  · exact tame_map (AdjoinRoot.of _) (tame_mul hθ hc)
  · exact tame_map (AdjoinRoot.of _) (tame_mul hθ (tame_inv hc))
theorem r_tame (h : U.Ok) (w : Pl F) : TameTaylorWilesSystems.IsTameChar w fun y =>
    (AdjoinRoot.of _ (algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E q N) (U.θ.loc w y : OE E)) : Aco E q N m) :=
  tame_map (AdjoinRoot.of _) (isTameChar_algebraMap_loc h w)

theorem z_mul (h : U.Ok) (hL : U.Lev J) (hK : U.Kap J lam κ) (w : Pl F) (hw : w ∈ U.Zs) :
    κ w 1 = 1 ∧ ∀ x ∈ J w, ∀ y ∈ J w, κ w (x * y) = κ w x * κ w y := by
  rcases mem_auxiliaryPlaces_iff.1 hw with ⟨h1, h2⟩ | h1 | rfl | rfl
  · have hm := Finset.mem_sdiff.2 ⟨h1, h2⟩
    have ht := r_tame h w
    refine ⟨?_, fun x hx y hy => ?_⟩
    · rw [hK.r w hm, Units.val_one, upperLeftBlock_one₄, det_one]; exact ht.1
    · rw [hL.r w hm] at hx hy
      rw [hK.r w hm, hK.r w hm, hK.r w hm]
      exact tameChar_det_upperLeft_mul ht hx hy
  · rw [hK.x w h1]; simp
  · have e1 := hK.w0 1
    refine ⟨by simpa using e1, fun x hx y hy => ?_⟩
    have e2 := hK.w0 (⟨x, hx⟩ * ⟨y, hy⟩)
    have : NeZero (l ^ m) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
    have e3 : (AdjoinRoot.root _ : Aco E q N m) ^ (Multiplicative.toAdd (lam (⟨x, hx⟩ * ⟨y, hy⟩))).val =
        AdjoinRoot.root _ ^ (Multiplicative.toAdd (lam ⟨x, hx⟩)).val * AdjoinRoot.root _ ^ (Multiplicative.toAdd (lam ⟨y, hy⟩)).val := by
      rw [map_mul, toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ root_pow, pow_add]
    rw [show x * y = ((⟨x, hx⟩ * ⟨y, hy⟩ : J U.w₀) : TameTaylorWilesSystems.Gv U.w₀ 4) from rfl, e2, e3, ← hK.w0, ← hK.w0]
  · rw [hK.c0]; simp

theorem j'_of (h : U.Ok) (hL : U.Lev J) (hK : U.Kap J lam κ) (hop : ∀ w, IsOpen (J w : Set (TameTaylorWilesSystems.Gv w 4)) ∧ J w ≤ TameTaylorWilesSystems.Kx w 4)
    (ho : ∀ w ∉ U.Y ∪ U.Zs, J w = TameTaylorWilesSystems.Kx w 4) (hF : FSPair U.w₀ (l ^ m) (J U.w₀) lam) :
    ∃ J', IsLev J' ∧ (∀ w ∉ U.Y ∪ U.Zs, J' w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) ∧
      ∀ w ∈ U.Y ∪ U.Zs, ∀ g ∈ J w, g ∈ J' w → κ w g = 1 := by
  let J₁ : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4) := fun w => if w ∈ U.Y ∪ U.Rs then SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin 4) 1 else J w
  let J' : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4) := Function.update J₁ U.w₀ (lam.ker.map (J U.w₀).subtype)
  have h0 : J' U.w₀ = lam.ker.map (J U.w₀).subtype := Function.update_self ..
  have h1 : ∀ w, w ≠ U.w₀ → J' w = J₁ w := fun w hw => Function.update_of_ne hw ..
  have hR : ∀ w ∉ U.Y ∪ U.Zs, w ≠ U.w₀ ∧ w ∉ U.Y ∪ U.Rs := fun w hw => by
    simp only [Finset.mem_union, not_or, mem_auxiliaryPlaces_iff, not_and, not_not] at hw ⊢
    exact ⟨hw.2.2.2.1, hw.1, fun e => hw.1 (hw.2.1 e)⟩
  have hout : ∀ w ∉ U.Y ∪ U.Zs, J' w = SymplecticTransfer.IntegralGLSubgroup w (Fin 4) := fun w hw => by
    rw [h1 w (hR w hw).1]
    simp only [J₁, if_neg (hR w hw).2]
    rw [ho w hw]; exact TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃
  refine ⟨J', ⟨fun w => ?_, ?_⟩, hout, fun w hw g hg hg' => ?_⟩
  · by_cases e : w = U.w₀
    · subst e
      rw [h0]
      exact ⟨hF.op.2.2, (Subgroup.map_subtype_le _).trans (hF.op.2.1.trans TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃.le)⟩
    rw [h1 w e]
    by_cases e' : w ∈ U.Y ∪ U.Rs
    · simp only [J₁, if_pos e']
      exact ⟨SymplecticTransfer.principalCongruenceSubgroupGL_open 1, SymplecticTransfer.principalCongruenceSubgroupGL_le₄ 1⟩
    · simp only [J₁, if_neg e']
      exact ⟨(hop w).1, (hop w).2.trans TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃.le⟩
  · refine (U.Y ∪ U.Zs).finite_toSet.subset fun w hw => ?_
    by_contra e
    exact hw (hout w (by simpa using e))
  · by_cases e : w = U.w₀
    · subst e
      rw [h0] at hg'
      obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.1 hg'
      have := hK.w0 u
      rw [MonoidHom.mem_ker] at hu
      rw [hu] at this
      simpa using this
    rw [h1 w e] at hg'
    rcases Finset.mem_union.1 hw with hy | hz
    · have hc : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin 4) 1 := by
        simpa only [J₁, if_pos (Finset.mem_union_left _ hy)] using hg'
      have hd : ∀ i, Valued.v (g.val i i - 1) < 1 := fun i => by
        have := c1_lt hc i i
        rwa [Matrix.sub_apply, Matrix.one_apply_eq] at this
      rw [hK.y w hy, (isTameChar_ch₂ h hy 0).2.2 _ (hd 0), (isTameChar_ch₂ h hy 1).2.2 _ (hd 1), one_mul]
    rcases mem_auxiliaryPlaces_iff.1 hz with ⟨h2, h3⟩ | h2 | h2 | h2
    · have hc : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin 4) 1 := by
        simpa only [J₁, if_pos (Finset.mem_union_right _ h2)] using hg'
      rw [hK.r w (Finset.mem_sdiff.2 ⟨h2, h3⟩)]
      have := (r_tame h w).2.2 _ (valued_det_upperLeft_sub_one_lt_one hc)
      exact this
    · rw [hK.x w h2]; rfl
    · exact absurd h2 e
    · subst h2; rw [hK.c0]; rfl
end ArithmeticGroupCohomology.LevelShapeExistence
end
end
section
open CharactersWithLocalConditions LocalLiftingRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology.LevelShapeExistence
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ] {U : PGLCohomologyData F E q N m Λ}

theorem conj_mem_auxiliaryPlaces (h : U.Ok) (w : Pl F) (hw : w ∈ U.Zs) : cP (E := F) w ∈ U.Zs ∧ cP (E := F) w ≠ w := by
  rcases mem_auxiliaryPlaces_iff.1 hw with ⟨h1, h2⟩ | h1 | rfl | rfl
  · have hc := h.cj U.Rs (by simp) w h1
    exact ⟨mem_auxiliaryPlaces_iff.2 (.inl ⟨hc.1, fun e => h2 (cc w ▸ (h.cj U.Y (by simp) _ e).1)⟩), hc.2.1⟩
  · have hc := h.cj U.Xs (by simp) w h1
    exact ⟨mem_auxiliaryPlaces_iff.2 (.inr (.inl hc.1)), hc.2.1⟩
  · exact ⟨mem_auxiliaryPlaces_iff.2 (.inr (.inr (.inr rfl))), w0_spl h⟩
  · rw [cc]
    exact ⟨mem_auxiliaryPlaces_iff.2 (.inr (.inr (.inl rfl))), (w0_spl h).symm⟩

theorem idx (h : U.Ok) (x : Pl F × ℕ) (hx : x ∈ U.I4) :
    x.1 ∉ U.Zs ∧ cP (E := F) x.1 ≠ x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ 4 := by
  rcases hx with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
  · refine ⟨fun e => ?_, h2, h3, h4⟩
    simp only [PGLCohomologyData.B4, Finset.mem_union, not_or] at h1
    rcases mem_auxiliaryPlaces_iff.1 e with e | e | e | e
    · exact h1.2 e.1
    · exact h1.1.2 e
    · exact h1.1.1 (e ▸ w0_B h)
    · exact h1.1.1 (e ▸ h.cjB _ (w0_B h))
  · have hy := h.sub.1 h1
    refine ⟨not_mem_auxiliaryPlaces_of_mem h hy, (h.cj U.Y (by simp) _ hy).2.1, ?_⟩
    rcases h2 with e | e
    · omega
    · exact e.2.2.2

theorem valued_entry_lt_one_of_inP {w : Pl F} (hm : 0 < m) {x : Matrix (Fin 4) (Fin 4) (Fv w)} (h : InP w (4 * (m : ℤ)) x) (i j) :
    Valued.v (x i j) < 1 := by
  have hp : ∀ i, 0 ≤ fsPos i ∧ fsPos i ≤ 3 := by
    intro i; fin_cases i <;> simp [fsPos]
  have := h i j 1 (by have := hp i; have := hp j; omega)
  exact lt_of_le_of_lt this (by
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num))
end ArithmeticGroupCohomology.LevelShapeExistence
namespace ArithmeticGroupCohomology
theorem shapeEx_of (hFS : FintzenShinPairExists₂) (hLU : UnitaryLocalEmbeddingExists) (hSy : UnitarySystemExists) (hLS : LocStr) : ShapeEx := by
  intro l _ F _ _ E q N m Λ _ _ U h
  obtain ⟨⟨J₀, lam, hF⟩, -⟩ := hFS F U.w₀ l m Fact.out h.pos.1 (h.spl _ h.w0.1).1
  obtain ⟨J, rfl, ho, hop, hlv⟩ := LevelShapeExistence.lev_of h J₀ lam hF
  have hLev := hlv ⟨lam, hF⟩
  obtain ⟨κ, hK⟩ := LevelShapeExistence.kap_of h J lam
  let j : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 →* UUa F := fun w =>
    if hw : cP (E := F) w ≠ w then Classical.choose (hLU F w hw).exists else 1
  have hj : ∀ w, cP (E := F) w ≠ w → IsUnitaryLocalEmbedding w (j w) := fun w hw => by
    simp only [j, dif_pos hw]
    exact Classical.choose_spec (hLU F w hw).exists
  let D : Shape F := ⟨U.Y, U.Zs, J, U.ϖ, U.I4, j⟩
  have hD : D.Ok := ⟨⟨fun w hw => ⟨(h.cj U.Y (by simp) w hw).1, (h.cj U.Y (by simp) w hw).2.1, LevelShapeExistence.not_mem_auxiliaryPlaces_of_mem h hw⟩,
    LevelShapeExistence.conj_mem_auxiliaryPlaces h⟩, hLev.y, ho, hop, h.tm.2, LevelShapeExistence.idx h, hj⟩
  obtain ⟨⟨Y⟩, hY⟩ := hSy F D (Aco E q N m) κ U.ch hD
    (fun w hw => ⟨LevelShapeExistence.isTameChar_ch₂ h hw, hK.y w hw⟩) (LevelShapeExistence.z_mul h hLev hK)
  obtain ⟨J', hl', ho', hk'⟩ := LevelShapeExistence.j'_of h hLev hK hop ho hF.fs
  refine ⟨D, κ, Y, lam, hD, rfl, rfl, rfl, rfl, hLev, hK, hF, hF.fs, ?_, ⟨J', hl', ho', fun k hk => ?_⟩, ?_,
    fun w a b => hY Y w a b⟩
  · intro k hk i j'
    have := LevelShapeExistence.valued_entry_lt_one_of_inP h.pos.1 ((hF.mem k).1 hk) i j'
    rwa [Matrix.sub_apply] at this
  · have hmJ : ∀ w, unitaryComponent w k.1 ∈ J w := fun w => by
      have hk2 : k.1 ∈ unitaryProductLevel₃ D.J := Y.hK.le k.2
      exact Subgroup.mem_iInf.1 hk2 w
    apply Units.ext
    rw [Units.val_one, Y.hχ k]
    exact Finset.prod_eq_one fun w hw => hk' w hw _ (hmJ w) (Subgroup.mem_iInf.1 hk w)
  · intro w hw g hg
    obtain ⟨hK', hl, -⟩ := hY Y w (LevelShapeExistence.not_mem_auxiliaryPlaces_of_mem h hw) (h.cj U.Y (by simp) w hw).2.1
    have hgJ : g ∈ (Y.L.res (D.j w)).K := by
      rw [hK']
      show g ∈ J w
      rw [hLev.y w hw]
      exact hg
    rcases hl with ⟨e, -⟩ | ⟨-, -, e⟩
    · exact absurd ((hLev.y w hw).symm.trans (hK'.symm.trans e)) (LevelShapeExistence.iwahori_ne_maximalCompact w)
    · have hm : D.j w g ∈ Y.L.K := hgJ
      rw [Level.chi, dif_pos hm]
      exact e ⟨g, hgJ⟩
end ArithmeticGroupCohomology
end
end
