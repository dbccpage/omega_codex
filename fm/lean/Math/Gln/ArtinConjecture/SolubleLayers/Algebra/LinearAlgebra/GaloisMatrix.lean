import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Defs

namespace ArtinSoluble
open Matrix Charts

structure GalMat (R ι : Type) where
  n : ℕ
  B : Matrix (Fin n) (Fin n ⊕ ι) R
  C : Matrix (ι ⊕ ι) (Fin n ⊕ ι) R

namespace GalMat

variable {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι] (M : GalMat R ι)

def vec (a : ι → ι ⊕ ι) : R := (fromRows M.B (M.C.submatrix a id)).det

def rows (x y : ι → R) : Matrix ι (Fin M.n ⊕ ι) R := Matrix.of fun w => x w • M.C (.inr w) + y w • M.C (.inl w)

def form (x y : ι → R) : R := (fromRows M.B (M.rows x y)).det

abbrev map (f : R →+* R') : GalMat R' ι := ⟨M.n, M.B.map f, M.C.map f⟩

def image : Submodule R (ι ⊕ ι → R) := (LinearMap.ker M.B.mulVecLin).map M.C.mulVecLin

theorem vec_map (f : R →+* R') (a) : (M.map f).vec a = f (M.vec a) := by
  rw [vec, vec, RingHom.map_det]; congr 1; ext (i | i) j <;> rfl

def multi : MultilinearMap R (fun _ : ι => Fin M.n ⊕ ι → R) R :=
  (detRowAlternating (n := Fin M.n ⊕ ι) (R := R)).toMultilinearMap.currySum M.B

theorem multi_apply (g : ι → Fin M.n ⊕ ι → R) : M.multi g = (fromRows M.B (Matrix.of g)).det := rfl

theorem form_eq (x y : ι → R) :
    M.form x y = ∑ J : Finset ι, M.vec (sel J) * ((∏ w ∈ J, x w) * ∏ w ∈ Jᶜ, y w) := by
  have h : M.form x y = M.multi ((fun w => x w • M.C (.inr w)) + fun w => y w • M.C (.inl w)) := rfl
  rw [h, MultilinearMap.map_add_univ]
  refine Finset.sum_congr rfl fun J _ => ?_
  have : J.piecewise (fun w => x w • M.C (.inr w)) (fun w => y w • M.C (.inl w)) =
      fun w => J.piecewise x y w • M.C (sel J w) := by
    funext w; by_cases h : w ∈ J <;> simp [h, sel]
  rw [this, MultilinearMap.map_smul_univ, Finset.prod_piecewise, smul_eq_mul, mul_comm, Finset.univ_inter]
  rfl

theorem exists_basis (g : Matrix ι (Fin M.n ⊕ ι) R) (h : IsUnit (fromRows M.B g).det) :
    ∃ H : Matrix (Fin M.n ⊕ ι) ι R, M.B * H = 0 ∧ g * H = 1 ∧ (∀ v, M.B *ᵥ v = 0 → H *ᵥ (g *ᵥ v) = v) ∧
      ∀ g' : Matrix ι _ R, (fromRows M.B g').det = (fromRows M.B g).det * (g' * H).det := by
  obtain ⟨A, H, hN⟩ : ∃ A H, (fromRows M.B g)⁻¹ = fromCols A H := ⟨_, _, (fromCols_toCols _).symm⟩
  have h1 := mul_nonsing_inv _ h
  have h2 := nonsing_inv_mul _ h
  rw [hN] at h1 h2
  have h3 := h1
  rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_inj] at h3
  obtain ⟨a, b, -, d⟩ := h3
  refine ⟨H, b, d, fun v hv => ?_, fun g' => ?_⟩
  · have := congrArg (· *ᵥ v) h2
    simpa [fromCols_mul_fromRows, add_mulVec, ← mulVec_mulVec, hv] using this
  · have : (fromRows M.B g' * fromCols A H).det = (g' * H).det := by
      rw [fromRows_mul_fromCols, a, b, det_fromBlocks_zero₁₂, det_one, one_mul]
    rw [← this, mul_comm, ← det_mul, mul_assoc, h2, mul_one]

theorem exists_chart (J : Finset ι) (h : IsUnit (M.vec (sel J))) :
    ∃ A : Matrix ι ι R, M.image = graph J A ∧ ∀ a, M.vec a = M.vec (sel J) * pluckerVector₂ (frame J A) a := by
  obtain ⟨H, h1, h2, h3, h4⟩ := M.exists_basis _ h
  have hf : frame J (M.C.submatrix (complementCoordinate J) id * H) = M.C * H := by
    ext (i | i) j <;> by_cases hi : i ∈ J <;> simp [frame, ← h2, Matrix.mul_apply, sel, complementCoordinate, hi]
  have hc : ∀ (a : ι → ι ⊕ ι) v, (M.C *ᵥ v) ∘ a = M.C.submatrix a id *ᵥ v := fun _ _ => rfl
  refine ⟨M.C.submatrix (complementCoordinate J) id * H, le_antisymm ?_ ?_, fun a => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    change (M.C *ᵥ v) ∘ _ = _ *ᵥ ((M.C *ᵥ v) ∘ _)
    rw [hc, hc, ← mulVec_mulVec, h3 v hv]
  · intro v (hv : _ = _)
    refine ⟨H *ᵥ (v ∘ sel J), by simp [h1], ?_⟩
    have e1 : (M.C *ᵥ H *ᵥ (v ∘ sel J)) ∘ sel J = v ∘ sel J := by rw [hc, mulVec_mulVec, h2, one_mulVec]
    have e2 : (M.C *ᵥ H *ᵥ (v ∘ sel J)) ∘ complementCoordinate J = v ∘ complementCoordinate J := by rw [hc, mulVec_mulVec, hv]
    change M.C *ᵥ _ = v
    generalize M.C *ᵥ H *ᵥ (v ∘ sel J) = u at e1 e2
    ext (i | i) <;> have a := congrFun e1 i <;> have b := congrFun e2 i <;> by_cases hi : i ∈ J <;>
      simp [sel, complementCoordinate, hi] at a b <;> assumption
  · rw [hf]; exact h4 _

def strict (X Y : ι → R) : Matrix ((Fin M.n ⊕ ι) ⊕ ι) ((Fin M.n ⊕ ι) ⊕ ι) R :=
  fromBlocks (fromRows M.B (M.C.submatrix .inr id)) (fromRows 0 (diagonal Y)) (-M.C.submatrix .inl id)
    (diagonal X)

theorem det_strict_aux (X Y : ι → R) : (∏ w, X w) * (M.strict X Y).det = (∏ w, X w) * M.form X Y := by
  have : fromBlocks (diagonal (Sum.elim 1 X)) (fromRows 0 (diagonal (-Y))) 0 1 * M.strict X Y =
      fromBlocks (fromRows M.B (M.rows X Y)) 0 (-M.C.submatrix .inl id) (diagonal X) := by
    rw [strict, fromBlocks_multiply, fromBlocks_inj]
    refine ⟨?_, ?_, by simp, by simp⟩
    · ext (i | i) j <;> simp [rows]
    · ext (i | i) j
      · simp
      · by_cases h : i = j <;> simp [h, mul_comm]
  have := congrArg det this
  simpa [det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, form, mul_comm] using this

open Polynomial in
theorem det_strict (x y : ι → R) : (M.strict x y).det = M.form x y := by
  have h := (M.map Polynomial.C).det_strict_aux (fun w => X + Polynomial.C (x w)) (fun w => Polynomial.C (y w))
  have h2 := congrArg (evalRingHom 0)
    ((monic_prod_of_monic Finset.univ _ fun w _ => monic_X_add_C (x w)).isRegular.left h)
  rw [form, RingHom.map_det, RingHom.map_det] at h2
  rw [form]
  convert h2 using 2
  · ext ((i | i) | i) (j | j) <;> simp [strict, diagonal_apply, apply_ite (eval (0 : R))]
  · ext (i | i) j <;> simp [rows]

end GalMat
end ArtinSoluble
