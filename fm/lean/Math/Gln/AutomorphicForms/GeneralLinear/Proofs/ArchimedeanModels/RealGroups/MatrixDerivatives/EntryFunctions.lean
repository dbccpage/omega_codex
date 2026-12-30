import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MatrixDerivatives.DirectionalDerivative

open Filter Complex MeasureTheory Set Matrix
open scoped Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixDerivatives
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.GodementJacquet RamanujanSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def U (n : ℕ) (𝕜 : Type) [RCLike 𝕜] : Set (Mx n 𝕜) := {x | (Matrix.of x).det ≠ 0}
def vl (h : GL (Fin n) 𝕜) : Mx n 𝕜 := h.val

theorem U_open : IsOpen (U n 𝕜) := by
  have : Continuous fun x : Mx n 𝕜 => (Matrix.of x).det := Continuous.matrix_det continuous_id
  exact isOpen_ne_fun this continuous_const

theorem mem_U (h : GL (Fin n) 𝕜) : vl h ∈ U n 𝕜 := by
  have := (Matrix.isUnit_iff_isUnit_det h.val).1 h.isUnit
  exact this.ne_zero

theorem extendZero_apply_toMatrix (f : GL (Fin n) 𝕜 → ℂ) (h : GL (Fin n) 𝕜) : ex0 f (vl h) = f h := by
  have hu : IsUnit (Matrix.of (vl h)) := h.isUnit
  rw [ex0, dif_pos hu]; congr 1; exact Units.ext rfl

theorem exists_toMatrix_eq_of_mem {x : Mx n 𝕜} (hx : x ∈ U n 𝕜) : ∃ h, vl h = x := by
  have hu : IsUnit (Matrix.of x) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hx)
  exact ⟨hu.unit, rfl⟩

theorem extendZero_eq_of_forall_eq {f : GL (Fin n) 𝕜 → ℂ} {Ψ : Mx n 𝕜 → ℂ} (h : ∀ g, f g = Ψ (vl g)) : ∀ x ∈ U n 𝕜, ex0 f x = Ψ x := by
  intro x hx
  obtain ⟨g, rfl⟩ := exists_toMatrix_eq_of_mem hx
  rw [extendZero_apply_toMatrix, h]

def mulL (A : Matrix (Fin n) (Fin n) 𝕜) : Mx n 𝕜 →L[ℝ] Mx n 𝕜 := LinearMap.toContinuousLinearMap
  { toFun := fun x => (A * Matrix.of x : Matrix (Fin n) (Fin n) 𝕜)
    map_add' := fun x y => Matrix.mul_add A (Matrix.of x) (Matrix.of y)
    map_smul' := fun c x => Matrix.mul_smul A c (Matrix.of x) }

abbrev Sm (f : GL (Fin n) 𝕜 → ℂ) : Prop := SmoothAt (MonoidHom.id (GL (Fin n) 𝕜)) f

theorem smooth_iff_contDiffOn_extendZero (f : GL (Fin n) 𝕜 → ℂ) : Sm f ↔ ContDiffOn ℝ ∞ (ex0 f) (U n 𝕜) := by
  constructor
  · intro hf
    obtain ⟨Φ, h1, h2⟩ := hf 1
    exact h1.congr (extendZero_eq_of_forall_eq fun g => by
      have := h2 g
      simp only [one_mul, MonoidHom.id_apply] at this
      exact this)
  · intro h g
    refine ⟨fun x => ex0 f (mulL g.val x), ?_, fun y => ?_⟩
    · refine h.comp (mulL g.val).contDiff.contDiffOn fun x hx => ?_
      show (g.val * Matrix.of x).det ≠ 0
      rw [Matrix.det_mul]
      exact mul_ne_zero (mem_U g) hx
    · exact (extendZero_apply_toMatrix f (g * y)).symm

theorem smooth_of_contDiffOn {f : GL (Fin n) 𝕜 → ℂ} {Ψ : Mx n 𝕜 → ℂ} (h : ∀ g, f g = Ψ (vl g)) (hΨ : ContDiffOn ℝ ∞ Ψ (U n 𝕜)) : Sm f :=
  (smooth_iff_contDiffOn_extendZero f).2 (hΨ.congr (extendZero_eq_of_forall_eq h))

def P (k b : Fin n) (Φ : Mx n 𝕜 → ℂ) (x : Mx n 𝕜) : ℂ :=
  (D (singleTerm₂ k b 1) Φ x - I * D (singleTerm₂ k b RCLike.I) Φ x) / dd 𝕜

theorem partialDeriv_eq_entryDeriv_extendZero (k b : Fin n) (f : GL (Fin n) 𝕜 → ℂ) (g : GL (Fin n) 𝕜) : pd k b f g = P k b (ex0 f) (vl g) := rfl

theorem contDiffOn_entryDeriv {Φ : Mx n 𝕜 → ℂ} (h : ContDiffOn ℝ ∞ Φ (U n 𝕜)) (k b : Fin n) : ContDiffOn ℝ ∞ (P k b Φ) (U n 𝕜) :=
  ((contDiffOn_dirDeriv U_open h _).sub (contDiffOn_const.mul (contDiffOn_dirDeriv U_open h _))).div_const _

theorem P_congr {Φ Ψ : Mx n 𝕜 → ℂ} (he : ∀ x ∈ U n 𝕜, Φ x = Ψ x) (k b : Fin n) {x : Mx n 𝕜} (hx : x ∈ U n 𝕜) :
    P k b Φ x = P k b Ψ x := by
  rw [P, P, D_congr U_open he _ hx, D_congr U_open he _ hx]

theorem P_comm {Φ : Mx n 𝕜 → ℂ} (h : ContDiffOn ℝ ∞ Φ (U n 𝕜)) (k b k' b' : Fin n) {x : Mx n 𝕜} (hx : x ∈ U n 𝕜) :
    P k b (P k' b' Φ) x = P k' b' (P k b Φ) x := by
  have key : ∀ (k b : Fin n) (v : Mx n 𝕜), D v (P k b Φ) x =
      (D v (D (singleTerm₂ k b 1) Φ) x - I * D v (D (singleTerm₂ k b RCLike.I) Φ) x) / dd 𝕜 := fun k b v =>
    D_lin U_open (contDiffOn_dirDeriv U_open h _) (contDiffOn_dirDeriv U_open h _) _ v hx
  rw [P, P, key, key, key, key, D_comm U_open h (singleTerm₂ k b 1) (singleTerm₂ k' b' 1) hx,
    D_comm U_open h (singleTerm₂ k b 1) (singleTerm₂ k' b' RCLike.I) hx, D_comm U_open h (singleTerm₂ k b RCLike.I) (singleTerm₂ k' b' 1) hx,
    D_comm U_open h (singleTerm₂ k b RCLike.I) (singleTerm₂ k' b' RCLike.I) hx]
  ring

theorem P_mul {Φ Ψ : Mx n 𝕜 → ℂ} (h : ContDiffOn ℝ ∞ Φ (U n 𝕜)) (h' : ContDiffOn ℝ ∞ Ψ (U n 𝕜)) (k b : Fin n)
    {x : Mx n 𝕜} (hx : x ∈ U n 𝕜) : P k b (fun y => Φ y * Ψ y) x = P k b Φ x * Ψ x + Φ x * P k b Ψ x := by
  rw [P, P, P, D_mul U_open h h' _ hx, D_mul U_open h h' _ hx]; ring

theorem P_add {Φ Ψ : Mx n 𝕜 → ℂ} (h : ContDiffOn ℝ ∞ Φ (U n 𝕜)) (h' : ContDiffOn ℝ ∞ Ψ (U n 𝕜)) (k b : Fin n)
    {x : Mx n 𝕜} (hx : x ∈ U n 𝕜) : P k b (fun y => Φ y + Ψ y) x = P k b Φ x + P k b Ψ x := by
  rw [P, P, P, D_add U_open h h' _ hx, D_add U_open h h' _ hx]; ring

theorem extendZero_mul₄ (f f' : GL (Fin n) 𝕜 → ℂ) : ex0 (fun g => f g * f' g) = fun x => ex0 f x * ex0 f' x := by
  ext x; by_cases h : IsUnit (Matrix.of x) <;> simp [ex0, h]

theorem extendZero_add₂ (f f' : GL (Fin n) 𝕜 → ℂ) : ex0 (fun g => f g + f' g) = fun x => ex0 f x + ex0 f' x := by
  ext x; by_cases h : IsUnit (Matrix.of x) <;> simp [ex0, h]

def co (k b : Fin n) : Mx n 𝕜 →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun x => cc (x k b)
    map_add' := fun x y => by simp [cc]; ring
    map_smul' := fun c x => by simp [cc, RCLike.smul_re, RCLike.smul_im]; ring }

theorem co_apply (k b : Fin n) (x : Mx n 𝕜) : co k b x = cc (x k b) := rfl

theorem singleEntry_apply (k' b' k b : Fin n) (c : 𝕜) : singleTerm₂ k' b' c k b = if k' = k ∧ b' = b then c else 0 := by
  unfold singleTerm₂
  by_cases h1 : k' = k
  · subst h1
    by_cases h2 : b' = b
    · subst h2; simp
    · simp [h2, Pi.single_apply, Ne.symm h2]
  · simp [h1, Pi.single_apply, Ne.symm h1]

theorem P_co (k b k' b' : Fin n) (x : Mx n 𝕜) : P k' b' (fun y => co k b y) x = if k' = k ∧ b' = b then 1 else 0 := by
  have e : fderiv ℝ (fun y => co k b y) x = co k b := (co (𝕜 := 𝕜) k b).hasFDerivAt.fderiv
  rw [P, D, D, e, co_apply, co_apply, singleEntry_apply, singleEntry_apply]
  split_ifs with h
  · rw [div_eq_one_iff_eq realDegree_ne_zero, realDegree_eq_one_add_im_I]
    simp [cc]
    linear_combination (-(RCLike.im (RCLike.I : 𝕜) : ℂ)) * I_sq
  · simp [cc]

end GeneralLinearForms.Proofs₂.MatrixDerivatives
