import Gln.AbelianVarieties.UniformBounds.VarietiesToLattices

set_option autoImplicit false
noncomputable section

namespace AbelianUniformBounds.P.Lin
open Matrix AbelianVarietyPoints ThetaUniformization.UniformizationLemmas CategoryTheory ThetaBound

theorem map_ofReal_mulVec {κ ι : Type} [Fintype κ] (M : Matrix ι κ ℝ) (x : κ → ℝ) :
    (M.map Complex.ofReal *ᵥ fun i => (x i : ℂ)) = fun i => ((M *ᵥ x) i : ℂ) := by
  funext i
  simp [mulVec, dotProduct]

theorem matrix_map_ofReal_mul {α β γ : Type} [Fintype β] (M : Matrix α β ℝ) (N : Matrix β γ ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext i k
  simp [Matrix.mul_apply, Complex.ofReal_sum]

theorem lin_iff {κ ι : Type} [Fintype κ] [Fintype ι] {n n' : ℕ} {P : Matrix (Fin n) κ ℂ}
    {P' : Matrix (Fin n') ι ℂ} {j : Matrix κ κ ℝ} {j' : Matrix ι ι ℝ} (p : IsPeriod P j) (p' : IsPeriod P' j')
    {a : Matrix ι κ ℤ} :
    a.map ((↑) : ℤ → ℝ) * j = j' * a.map ((↑) : ℤ → ℝ) ↔
      ∃ T : Matrix (Fin n') (Fin n) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  have cast : a.map ((↑) : ℤ → ℂ) = (a.map ((↑) : ℤ → ℝ)).map Complex.ofReal := by
    ext
    simp
  rw [cast]
  generalize a.map ((↑) : ℤ → ℝ) = c
  refine ⟨fun h => ?_, fun ⟨T, h⟩ => Matrix.ext_iff_mulVec.2 fun x => p'.2.1 ?_⟩
  · have split : ∀ {m : ℕ} (Q : Matrix (Fin m) κ ℂ), Q * j.map Complex.ofReal = Complex.I • Q → ∀ x : κ → ℂ,
        Q *ᵥ x = Q *ᵥ fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) := fun Q q x => by
      have : (fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) : κ → ℂ) =
          (fun i => ((x i).re : ℂ)) + j.map Complex.ofReal *ᵥ fun i => ((x i).im : ℂ) := by
        rw [map_ofReal_mulVec]
        funext i
        simp
      rw [this, mulVec_add, mulVec_mulVec, q, smul_mulVec, ← mulVec_smul, ← mulVec_add]
      congr 1
      funext i
      simp [mul_comm Complex.I]
    have e1 : c.map Complex.ofReal * j.map Complex.ofReal = j'.map Complex.ofReal * c.map Complex.ofReal :=
      (matrix_map_ofReal_mul c j).symm.trans ((congrArg (Matrix.map · Complex.ofReal) h).trans (matrix_map_ofReal_mul j' c))
    have key : ∀ x : κ → ℂ, P *ᵥ x = 0 → (P' * c.map Complex.ofReal) *ᵥ x = 0 := fun x hx => by
      rw [split (P' * c.map Complex.ofReal)
          (by rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul]) x,
        p.2.1 (a₂ := 0) (((split P p.1 x).symm.trans hx).trans (mulVec_zero P).symm)]
      exact mulVec_zero _
    choose R hR using fun k : Fin n => p.2.2 (Pi.single k 1)
    have right : P * (of fun i k => (R k i : ℂ)) = 1 := by
      ext i k
      exact (congrFun (hR k) i).trans (by simp [Pi.single_apply, one_apply])
    refine ⟨P' * c.map Complex.ofReal * of fun i k => (R k i : ℂ),
      Matrix.ext_iff_mulVec.2 fun x => sub_eq_zero.1 ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec _ (P' * _), ← mulVec_sub]
    exact key _ (by rw [mulVec_sub, mulVec_mulVec, right, one_mulVec, sub_self])
  · have L2 : P' *ᵥ ((c * j).map Complex.ofReal *ᵥ fun i => (x i : ℂ)) =
        Complex.I • ((T * P) *ᵥ fun i => (x i : ℂ)) := by
      rw [matrix_map_ofReal_mul, mulVec_mulVec, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc, p.1, Matrix.mul_smul, smul_mulVec]
    have R2 : P' *ᵥ ((j' * c).map Complex.ofReal *ᵥ fun i => (x i : ℂ)) =
        Complex.I • ((T * P) *ᵥ fun i => (x i : ℂ)) := by
      rw [matrix_map_ofReal_mul, mulVec_mulVec, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul, ← h, smul_mulVec]
    exact ((congrArg (P' *ᵥ ·) (map_ofReal_mulVec (c * j) x)).symm.trans L2).trans
      ((congrArg (P' *ᵥ ·) (map_ofReal_mulVec (j' * c) x)).symm.trans R2).symm

variable {K : Fld} {A B : AbelianVarietyPoints.AbVar K} {e : Qb →+* ℂ} {g g' : ℕ}

theorem exists_T (F : ThetaBound.PeriodFrame A e g) (F' : ThetaBound.PeriodFrame B e g') {φ : AbelianVarietyPoints.Geo A →+ AbelianVarietyPoints.Geo B}
    (h : ThetaBound.IsAlgebraicMap φ) : ∃ T : Matrix (Fin g') (Fin g) ℂ, ∀ P z, AbelianVarietyPoints.AdditivePoints₂.map A e rfl P = F.exp z →
      AbelianVarietyPoints.AdditivePoints₂.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  obtain ⟨T, k⟩ := ThetaBound.exists_matrix_of_isAlg (A := cv A) (B := cv B) (e := e) (t := F.parameter) (t' := F'.parameter)
    (u := F.exp) (u' := F'.exp) h ⟨F.isExp.1, F.isExp.2, F.isExp.3, F.isExp.4⟩
    ⟨F'.isExp.1, F'.isExp.2, F'.isExp.3, F'.isExp.4⟩
  exact ⟨T, fun P z p => (ThetaGeometricPoints.GeometricBaseChange.ext_map h rfl rfl P).symm.trans ((congrArg _ p).trans (k z))⟩

theorem exists_map [NumberField K] (F : ThetaBound.PeriodFrame A e g) (F' : ThetaBound.PeriodFrame B e g')
    {T : Matrix (Fin g') (Fin g) ℂ} (k : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
    ∃ φ : AbelianVarietyPoints.Geo A →+ AbelianVarietyPoints.Geo B, ThetaBound.IsAlgebraicMap φ ∧
      ∀ P z, AbelianVarietyPoints.AdditivePoints₂.map A e rfl P = F.exp z → AbelianVarietyPoints.AdditivePoints₂.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  exact ThetaBound.exists_isAlg_of_matrix (A := cv A) (B := cv B) (u := F.exp) (u' := F'.exp)
    ⟨F.isExp.1, F.isExp.2, F.isExp.3, F.isExp.4⟩ ⟨F'.isExp.1, F'.isExp.2, F'.isExp.3, F'.isExp.4⟩ k

theorem map_eq_exp_period_mulVec {F : ThetaBound.PeriodFrame A e g} {F' : ThetaBound.PeriodFrame B e g'} {φ : AbelianVarietyPoints.Geo A →+ AbelianVarietyPoints.Geo B}
    {T : Matrix (Fin g') (Fin g) ℂ} {a : Matrix (ThetaBound.Rank g') (ThetaBound.Rank g) ℤ}
    (hT : T * F.period = F'.period * a.map ((↑) : ℤ → ℂ))
    (k : ∀ P z, AbelianVarietyPoints.AdditivePoints₂.map A e rfl P = F.exp z → AbelianVarietyPoints.AdditivePoints₂.map B e rfl (φ P) = F'.exp (T *ᵥ z)) (P : AbelianVarietyPoints.Geo A)
    (x : ThetaBound.Rank g → ℝ) (hx : AbelianVarietyPoints.AdditivePoints₂.map A e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ))) :
    AbelianVarietyPoints.AdditivePoints₂.map B e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((a.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ)) := by
  rw [k P _ hx, mulVec_mulVec, hT, ← mulVec_mulVec]
  refine congrArg (fun v => F'.exp (F'.period *ᵥ v)) ?_
  funext i
  simp [mulVec, dotProduct, Complex.ofReal_sum]

theorem dir1 [NumberField K] (F : ThetaBound.PeriodFrame A e g) (F' : ThetaBound.PeriodFrame B e g')
    {a : Matrix (ThetaBound.Rank g') (ThetaBound.Rank g) ℤ} (h : a.map ((↑) : ℤ → ℝ) * F.complex = F'.complex * a.map ((↑) : ℤ → ℝ)) :
    ∃ φ : AbelianVarietyPoints.Geo A →+ AbelianVarietyPoints.Geo B, ThetaBound.IsAlgebraicMap φ ∧
      ∀ P (x : ThetaBound.Rank g → ℝ), AbelianVarietyPoints.AdditivePoints₂.map A e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ)) →
        AbelianVarietyPoints.AdditivePoints₂.map B e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((a.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ)) := by
  obtain ⟨T, hT⟩ := (lin_iff F.isPeriod F'.isPeriod).1 h
  obtain ⟨φ, p, k⟩ := exists_map F F' (T := T) fun z hz => by
    obtain ⟨m, rfl⟩ := (F.kernel z).1 hz
    refine (F'.kernel _).2 ⟨a *ᵥ m, ?_⟩
    rw [mulVec_mulVec, hT, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  exact ⟨φ, p, map_eq_exp_period_mulVec hT k⟩

theorem dir2 (F : ThetaBound.PeriodFrame A e g) (F' : ThetaBound.PeriodFrame B e g') {φ : AbelianVarietyPoints.Geo A →+ AbelianVarietyPoints.Geo B}
    (h : ThetaBound.IsAlgebraicMap φ) :
    ∃ a : Matrix (ThetaBound.Rank g') (ThetaBound.Rank g) ℤ, a.map ((↑) : ℤ → ℝ) * F.complex = F'.complex * a.map ((↑) : ℤ → ℝ) ∧
      ∀ P (x : ThetaBound.Rank g → ℝ), AbelianVarietyPoints.AdditivePoints₂.map A e rfl P = F.exp (F.period *ᵥ fun i => (x i : ℂ)) →
        AbelianVarietyPoints.AdditivePoints₂.map B e rfl (φ P) = F'.exp (F'.period *ᵥ fun i => ((a.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ)) := by
  obtain ⟨T, k⟩ := exists_T F F' h
  choose c hc using fun l : ThetaBound.Rank g => (F'.kernel _).1 ((k 0 _ ((map_zero _).trans
    ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩).symm)).symm.trans (by rw [map_zero, map_zero]))
  have hT : T * F.period = F'.period * (of fun i l => c l i).map ((↑) : ℤ → ℂ) := by
    ext i l
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i
  exact ⟨_, (lin_iff F.isPeriod F'.isPeriod).2 ⟨T, hT⟩, map_eq_exp_period_mulVec hT k⟩

end AbelianUniformBounds.P.Lin

theorem AbelianUniformBounds.P.lin : AbelianUniformBounds.ComplexLinearityOfHoms := by
  unfold AbelianUniformBounds.ComplexLinearityOfHoms AbelianUniformBounds.Var
  intro K _ A B e g g' F F'
  exact ⟨fun a h => Lin.dir1 F F' h, fun φ h => Lin.dir2 F F' h⟩
