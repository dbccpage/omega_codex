import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.TensorProductMatrices
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.CongruenceSubstitution
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.ReductionToPrisms
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6cyc2

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def T1 (X : Setup K N) (g : GL (Fin N) K) : Matrix X.ι X.ι ℂ := Matrix.of fun i j =>
  if i.1 = j.1 ∧ i.2.2 = j.2.2 then ((g⁻¹).val.map i.1.1) i.2.1 j.2.1 else 0

def T2 (X : Setup K N) (g : GL (Fin N) K) : Matrix X.ι X.ι ℂ := Matrix.of fun i j =>
  if i.1 = j.1 ∧ i.2.1 = j.2.1 then (g.val.map i.1.1) j.2.2 i.2.2 else 0

theorem T1_col (X : Setup K N) (g : GL (Fin N) K) (f : X.ι → ℂ) (j : X.ι) :
    ∑ i, T1 X g i j * f i = ∑ a, ((g⁻¹).val.map j.1.1) a j.2.1 * f (j.1, a, j.2.2) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j.1]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single j.2.2]
    · simp [T1]
    · intro b _ hb; simp [T1, hb]
    · simp
  · intro σ _ hσ
    exact Finset.sum_eq_zero fun p _ => by simp [T1, hσ]
  · simp

theorem T1_row (X : Setup K N) (g : GL (Fin N) K) (f : X.ι → ℂ) (i : X.ι) :
    ∑ j, T1 X g i j * f j = ∑ a, ((g⁻¹).val.map i.1.1) i.2.1 a * f (i.1, a, i.2.2) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i.1]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single i.2.2]
    · simp [T1]
    · intro b _ hb; simp [T1, Ne.symm hb]
    · simp
  · intro σ _ hσ
    exact Finset.sum_eq_zero fun p _ => by simp [T1, Ne.symm hσ]
  · simp

theorem T2_col (X : Setup K N) (g : GL (Fin N) K) (f : X.ι → ℂ) (j : X.ι) :
    ∑ i, T2 X g i j * f i = ∑ e, (g.val.map j.1.1) j.2.2 e * f (j.1, j.2.1, e) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j.1]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single j.2.1]
    · refine Finset.sum_congr rfl fun e _ => ?_
      simp [T2]
    · intro a _ ha
      exact Finset.sum_eq_zero fun e _ => by simp [T2, ha]
    · simp
  · intro σ _ hσ
    exact Finset.sum_eq_zero fun p _ => by simp [T2, hσ]
  · simp

theorem T2_row (X : Setup K N) (g : GL (Fin N) K) (f : X.ι → ℂ) (i : X.ι) :
    ∑ j, T2 X g i j * f j = ∑ b, (g.val.map i.1.1) b i.2.2 * f (i.1, i.2.1, b) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i.1]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single i.2.1]
    · refine Finset.sum_congr rfl fun e _ => ?_
      simp [T2]
    · intro a _ ha
      exact Finset.sum_eq_zero fun e _ => by simp [T2, Ne.symm ha]
    · simp
  · intro σ _ hσ
    exact Finset.sum_eq_zero fun p _ => by simp [T2, Ne.symm hσ]
  · simp


theorem congruence_apply {J : Type} [Fintype J] [DecidableEq J] (S : Matrix J J ℂ) (H : J → J → ℂ) (i j : J) :
    cj S H i j = ∑ k, S k i * ∑ k', H k k' * star (S k' j) := by
  show (Sᵀ * Matrix.of H * (Sᵀ)ᴴ) i j = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem T1_col' (X : Setup K N) (g : GL (Fin N) K) (f : X.ι → ℂ) (j : X.ι) :
    ∑ i, f i * star (T1 X g i j) = ∑ a, f (j.1, a, j.2.2) * star (((g⁻¹).val.map j.1.1) a j.2.1) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j.1]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single j.2.2]
    · simp [T1]
    · intro b _ hb; simp [T1, hb]
    · simp
  · intro σ _ hσ
    exact Finset.sum_eq_zero fun p _ => by simp [T1, hσ]
  · simp

theorem T2_col' (X : Setup K N) (g : GL (Fin N) K) (f : X.ι → ℂ) (j : X.ι) :
    ∑ i, f i * star (T2 X g i j) = ∑ e, f (j.1, j.2.1, e) * star ((g.val.map j.1.1) j.2.2 e) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j.1]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single j.2.1]
    · refine Finset.sum_congr rfl fun e _ => ?_
      simp [T2]
    · intro a _ ha
      exact Finset.sum_eq_zero fun e _ => by simp [T2, ha]
    · simp
  · intro σ _ hσ
    exact Finset.sum_eq_zero fun p _ => by simp [T2, hσ]
  · simp

theorem hermitianMatrix_isHermitian₂ (x : Fin N → Fin N → ℝ) : (hm x).IsHermitian := by
  ext a b
  apply Complex.ext <;> simp [hm, Matrix.conjTranspose_apply] <;> ring

theorem map_inv_eq (σ : K →+* ℂ) (g : GL (Fin N) K) : (g.val.map σ)⁻¹ = (g⁻¹).val.map σ := by
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ σ.map_zero σ.map_one]

theorem hermitianMatrix_act₂ (X : Setup K N) (g : GL (Fin N) K) (x : X.H) (σ : X.Φ) :
    hm (X.act g x σ) = g.val.map σ.1 * hm (x σ) * (g.val.map σ.1)ᴴ :=
  hermitianMatrix_realCoords _ (Matrix.isHermitian_mul_mul_conjTranspose _ (hermitianMatrix_isHermitian₂ _))

theorem inv_act (X : Setup K N) (g : GL (Fin N) K) (x : X.H) (σ : X.Φ) :
    (hm (X.act g x σ))⁻¹ = ((g⁻¹).val.map σ.1)ᴴ * (hm (x σ))⁻¹ * (g⁻¹).val.map σ.1 := by
  rw [hermitianMatrix_act₂, Matrix.mul_inv_rev, Matrix.mul_inv_rev, map_inv_eq, ← Matrix.conjTranspose_nonsing_inv, map_inv_eq,
    Matrix.mul_assoc]

theorem form_act_left_eq_congruence (X : Setup K N) (g : GL (Fin N) K) (x x' : X.H) :
    F0 X (X.act g x) x' = cj (T1 X g) (F0 X x x') := by
  funext i j
  rw [congruence_apply, T1_col]
  simp only [T1_col']
  obtain ⟨σ, a0, b⟩ := i
  obtain ⟨σ', c, d⟩ := j
  by_cases hσ : σ = σ'
  · subst hσ
    simp only [F0, Setup.form, Matrix.of_apply, if_true, inv_act, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => ?_
    ring
  · simp [F0, Setup.form, hσ]

theorem form_act_right_eq_congruence (X : Setup K N) (g : GL (Fin N) K) (x x' : X.H) :
    F0 X x (X.act g x') = cj (T2 X g) (F0 X x x') := by
  funext i j
  rw [congruence_apply, T2_col]
  simp only [T2_col']
  obtain ⟨σ, a0, b⟩ := i
  obtain ⟨σ', c, d⟩ := j
  by_cases hσ : σ = σ'
  · subst hσ
    simp only [F0, Setup.form, Matrix.of_apply, if_true, hermitianMatrix_act₂, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
    ring
  · simp [F0, Setup.form, hσ]


theorem getD_map_zero {α β : Type} [Zero α] [Zero β] (f : α → β) (hf : f 0 = 0) (l : List α) (k : ℕ) :
    (l.map f).getD k 0 = f (l.getD k 0) := by
  induction l generalizing k with
  | nil => simp [hf]
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k => simp only [List.map_cons, List.getD_cons_succ]; exact ih k

section gen
variable {W E : Type} [AddCommGroup W] [Module ℝ W] [AddCommGroup E] [Module ℝ E]

theorem linV_comp_linearMap {F F' : Type} [AddCommGroup F] [Module ℝ F] [AddCommGroup F'] [Module ℝ F'] (f : F →ₗ[ℝ] F')
    {n : ℕ} (V : Fin (n + 1) → F) (u : Fin n → ℝ) : affineSimplexMap (fun k => f (V k)) u = f (affineSimplexMap V u) := by
  simp [affineSimplexMap, map_add, map_sum, map_smul, map_sub]

theorem cellG_eq_apply_linV (G : W × W → E) {n : ℕ} (l : List (W × W)) (u : Fin n → ℝ) :
    curvedCell G l u = G (affineSimplexMap (fun k : Fin (n + 1) => l.getD k 0) u) := by
  unfold curvedCell
  congr 1
  ext <;> simp [affineSimplexMap, Prod.fst_sum, Prod.snd_sum]

theorem homG_map_of_equivariant (G G' : W × W → E) (f : W × W →ₗ[ℝ] W × W) (L : E →ₗ[ℝ] E) (hG : ∀ p, G (f p) = L (G' p))
    {n : ℕ} (l : List (W × W)) (z : ℝ × (Fin n → ℝ)) : straightLineCellHomotopy G (l.map f) z = L (straightLineCellHomotopy G' l z) := by
  have hget : ∀ k : ℕ, (l.map f).getD k 0 = f (l.getD k 0) := fun k => getD_map_zero f (map_zero f) l k
  simp only [straightLineCellHomotopy, cellG_eq_apply_linV, affineCell, hget, hG]
  rw [linV_comp_linearMap f, hG, linV_comp_linearMap L, map_add, map_smul, map_smul]

end gen

theorem hermitianCoords_add₃ (M M' : Matrix (Fin N) (Fin N) ℂ) : un (M + M') = un M + un M' := by
  funext a b; simp [un]; ring

theorem hermitianCoords_smul₃ (r : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) : un (r • M) = r • un M := by
  funext a b; simp [un]; ring

def congruenceActionLinear₂ (X : Setup K N) (g : GL (Fin N) K) : X.H →ₗ[ℝ] X.H where
  toFun := X.act g
  map_add' x y := by
    funext σ
    simp only [Setup.act, Pi.add_apply, hermitianMatrix_add₃, Matrix.mul_add, Matrix.add_mul, hermitianCoords_add₃]
  map_smul' r x := by
    funext σ
    simp only [Setup.act, Pi.smul_apply, hermitianMatrix_smul₂, Matrix.mul_smul, Matrix.smul_mul, hermitianCoords_smul₃, RingHom.id_apply]

theorem homG_map_act_left (X : Setup K N) (g : GL (Fin N) K) {n : ℕ} (l : List (X.H × X.H)) (z : ℝ × (Fin n → ℝ)) :
    straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) (l.map (Prod.map (X.act g) id)) z =
      cj (T1 X g) (straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) l z) := by
  have := homG_map_of_equivariant (fun p : X.H × X.H => F0 X p.1 p.2) (fun p : X.H × X.H => F0 X p.1 p.2)
    (LinearMap.prodMap (congruenceActionLinear₂ X g) LinearMap.id) (cjL (T1 X g)) (fun p => form_act_left_eq_congruence X g p.1 p.2) l z
  simp only [LinearMap.coe_prodMap] at this
  exact this

theorem homG_map_act_right (X : Setup K N) (g : GL (Fin N) K) {n : ℕ} (l : List (X.H × X.H)) (z : ℝ × (Fin n → ℝ)) :
    straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) (l.map (Prod.map id (X.act g))) z =
      cj (T2 X g) (straightLineCellHomotopy (fun p : X.H × X.H => F0 X p.1 p.2) l z) := by
  have := homG_map_of_equivariant (fun p : X.H × X.H => F0 X p.1 p.2) (fun p : X.H × X.H => F0 X p.1 p.2)
    (LinearMap.prodMap LinearMap.id (congruenceActionLinear₂ X g)) (cjL (T2 X g)) (fun p => form_act_right_eq_congruence X g p.1 p.2) l z
  simp only [LinearMap.coe_prodMap] at this
  exact this

end ArtinGaloisProofs.z6cyc2
