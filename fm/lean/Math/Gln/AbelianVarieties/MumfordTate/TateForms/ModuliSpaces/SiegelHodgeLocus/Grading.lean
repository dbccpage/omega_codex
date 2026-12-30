import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelHodgeLocus.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.Existence
import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.DerivationBaseChange
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.LieAlgebraBasis

open Complex Matrix

namespace MumfordTateTateForms.AH

variable {g d e : ℕ} {J : Type} [Fintype J] [DecidableEq J] {w : Ten ℤ J (g + g)}
  {k : Mat ℝ (g + g)} {Ω u A : Mat ℂ g} {β : Mat ℤ (g + g)}

theorem gr_adj {S : Type} [CommRing S] {n : ℕ} (X : Mat S n) (x y : Ten S J n) :
    x ⬝ᵥ der X y = der Xᵀ x ⬝ᵥ y := by
  simp only [dotProduct, der, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (γ := J → Fin n)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Fintype.sum_bijective (fun p : (J → Fin n) × Fin n => (Function.update p.1 s p.2, p.1 s))
    (Function.Involutive.bijective fun p => by simp) _ _ fun p => ?_
  simp
  ring

theorem gr_key {n : ℕ} {E : Mat ℝ n} {N : Mat ℂ n} {c : ℂ} (hE : Eᵀ = -E) (hN : Nᵀ = N)
    (h : cx E * N - N * cx E = c • N) {v : Ten ℝ J n} (hv : der (cx E + N) (fun i => (v i : ℂ)) = 0) :
    der E v = 0 := by
  obtain ⟨L, hL⟩ := exists_derLin (S := ℂ) (J := J) (n := n)
  have m : (fun i => ((der E v i : ℝ) : ℂ)) = der (cx E) fun i => (v i : ℂ) := der_map ofRealHom v E
  set x : Ten ℂ J n := fun i => (v i : ℂ)
  have t : ∀ a b : Ten ℂ J n, a ⬝ᵥ der (cx E) b = -(der (cx E) a ⬝ᵥ b) := fun a b => by
    rw [gr_adj, show (cx E)ᵀ = -cx E by rw [complexify_transpose, hE]; ext; simp [cx], ← hL, map_neg,
      LinearMap.neg_apply, hL, neg_dotProduct]
  have e : der N x = -der (cx E) x := by
    rw [← hL, map_add, LinearMap.add_apply, hL, hL] at hv
    exact eq_neg_of_add_eq_zero_right hv
  have q := congrArg (x ⬝ᵥ ·) (der_comm (cx E) N x)
  have z := t x x
  rw [h, ← hL, map_smul, LinearMap.smul_apply, hL, dotProduct_sub, gr_adj N, hN, t x (der N x), e,
    dotProduct_smul, dotProduct_neg, dotProduct_neg, neg_dotProduct, smul_eq_mul] at q
  rw [dotProduct_comm (der _ _)] at z
  have r : der (cx E) x ⬝ᵥ der (cx E) x = 0 := by linear_combination q / 2 + c / 4 * z
  rw [← m] at r
  refine dotProduct_self_eq_zero.1 (ofReal_injective ?_)
  simpa [dotProduct] using r

theorem complexStructure_mem_symplectic_lieAlgebra (hk : IsSymplecticMatrix k) : IsInSymplecticLieAlgebra (FrameComplexStructure₅ k) := by
  have h := IsInSymplecticLieAlgebra.conj (X := StandardAlternatingMatrix₂ ℝ g) (by rw [IsInSymplecticLieAlgebra, symplecticForm_transpose, Matrix.neg_mul, neg_add_cancel]) hk.inv
  rwa [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hk.isUnit)] at h

theorem IsJ.eq_complexStructure_of_period (hk : IsSymplecticMatrix k) {ξ} (h : IsJ (per (cx k)) ξ) : ξ = FrameComplexStructure₅ k := by
  obtain ⟨B, -, e⟩ := symplectic_frame_period_factorisation hk
  have := eq_zero_of_basePeriodMatrix_mul_eq_zero (k * (ξ - FrameComplexStructure₅ k)) (by
    rw [complexifyMatrix_mul₂, ← Matrix.mul_assoc, e, Matrix.mul_assoc, complexify_sub_eq, Matrix.mul_sub, h,
      periodMatrix_mul_complexStructure hk, sub_self, Matrix.mul_zero])
  exact sub_eq_zero.1 (hk.isUnit.mul_right_eq_zero.1 this)

theorem loc_of_grading (h : Sieg Ω) {Z : Mat ℂ (g + g)} (hZ : IsInSymplecticLieAlgebra Z) (hI : NormalizedPeriodMatrix Ω * Z = I • NormalizedPeriodMatrix Ω)
    (hw : der Z (fun i => (w i : ℂ)) = 0) : Ω ∈ Loc w := by
  obtain ⟨k, hk, rfl⟩ := h.exists_frame
  obtain ⟨B, -, e⟩ := symplectic_frame_period_factorisation hk
  have kc : IsSymplecticMatrix (cx k) := hk.map ofRealHom
  obtain ⟨N, hN⟩ : ∃ N, cx k * Z * (cx k)⁻¹ = StandardAlternatingMatrix₂ ℂ g + N := ⟨_, (add_sub_cancel _ _).symm⟩
  have s := hZ.conj kc
  have p : NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * N = 0 := by
    have := congrArg (NormalizedPeriodMatrix (I • (1 : Mat ℂ g)) * ·) hN
    simp only [← Matrix.mul_assoc] at this
    rwa [e, Matrix.mul_assoc B, hI, Matrix.mul_smul, ← e, Matrix.smul_mul, Matrix.mul_assoc,
      symplectic_matrix_mul_inv_cancel kc, Matrix.mul_one, Matrix.mul_add, basePeriodMatrix_mul_symplecticMatrix, left_eq_add] at this
  have a : StandardAlternatingMatrix₂ ℂ g * N = -I • N := by
    rw [mul_eq_add_column_row_blocks, periodMatrix_submatrix_castAdd, periodMatrix_submatrix_natAdd] at p
    ext i j
    induction i using Fin.addCases with
    | left i => rw [symplecticMatrix_mul_castAdd]; have := congrFun (congrFun p i) j; simp at this ⊢; linear_combination this
    | right i =>
      rw [symplecticMatrix_mul_natAdd]; have := congrFun (congrFun p i) j; simp at this ⊢
      linear_combination -I * this + N (Fin.castAdd g i) j * I_sq
  have a' : Nᵀ * StandardAlternatingMatrix₂ ℂ g = I • Nᵀ := by simpa [symplecticForm_transpose] using congrArg transpose a
  have y : Nᵀ = N := by
    rw [hN, IsInSymplecticLieAlgebra, transpose_add, symplecticForm_transpose, Matrix.add_mul, Matrix.mul_add, a, a'] at s
    refine smul_right_injective _ I_ne_zero (sub_eq_zero.1 (Eq.trans ?_ s))
    simp only [Matrix.neg_mul, neg_smul]
    abel
  have z : der (StandardAlternatingMatrix₂ ℝ g) (ev (fun i => (w i : ℝ)) k⁻¹) = 0 := by
    refine gr_key (c := -I - I) symplecticForm_transpose y (by rw [complexify_symplecticMatrix_eq, a, ← y, sub_smul, y, ← y, a']) ?_
    have m : (fun i => ((ev (fun i => (w i : ℝ)) k⁻¹ i : ℝ) : ℂ)) = ev (fun i => (w i : ℂ)) (cx k⁻¹) :=
      ev_map ofRealHom _ _
    rw [m, complexify_symplecticMatrix_eq, ← hN, complexifyMatrix_inv, der_ev (X := Z), hw]
    · ext; simp [ev]
    · simp only [← Matrix.mul_assoc, symplectic_matrix_inv_mul_cancel kc, Matrix.one_mul]
  refine ⟨h, _, periodMatrix_mul_complexStructure hk, ?_⟩
  rw [← tensorEval_inv_tensorEval hk fun i => (w i : ℝ), der_ev (X := StandardAlternatingMatrix₂ ℝ g), z]
  · ext; simp [ev]
  · simp only [FrameComplexStructure₅, ← Matrix.mul_assoc, symplectic_matrix_mul_inv_cancel hk, Matrix.one_mul]

theorem loc_iff (hk : IsSymplecticMatrix k) : per (cx k) ∈ Loc w ↔ Kill (FrameComplexStructure₅ k) fun i => (w i : ℚ) := by
  simp only [Kill, Rat.cast_intCast]
  exact ⟨fun ⟨_, _, a, b⟩ => a.eq_complexStructure_of_period hk ▸ b, fun h => ⟨(isUnit_submatrix_and_siegel_period_of_isSp hk).2, _, periodMatrix_mul_complexStructure hk, h⟩⟩

theorem gr_conj (h : Ω ∈ Loc w) (s : Sieg u) {T} (hT : IsSymplecticMatrix T) (hA : IsUnit A) (e : NormalizedPeriodMatrix Ω * T = A * NormalizedPeriodMatrix u)
    {w' : Ten ℤ J (g + g)} {c : ℂ} (e' : ev (c • fun i => (w i : ℂ)) T = fun i => (w' i : ℂ)) :
    u ∈ Loc w' := by
  obtain ⟨h, ξ, a, b⟩ := h
  obtain ⟨k, hk, rfl⟩ := h.exists_frame
  obtain ⟨L, hL⟩ := exists_derLin (S := ℂ) (J := J) (n := g + g)
  have i : IsInSymplecticLieAlgebra (cx ξ) := (a.eq_complexStructure_of_period hk ▸ complexStructure_mem_symplectic_lieAlgebra hk).map ofRealHom
  have i := i.conj hT.inv
  rw [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hT.isUnit)] at i
  have m : T * (T⁻¹ * cx ξ * T) = cx ξ * T := by
    simp only [← Matrix.mul_assoc, symplectic_matrix_mul_inv_cancel hT, Matrix.one_mul]
  refine loc_of_grading s i ?_ ?_
  · have := hA.invertible
    refine Matrix.mul_right_injective_of_invertible A ?_
    simp only
    rw [← Matrix.mul_assoc, Matrix.mul_smul, ← e, Matrix.mul_assoc, m, ← Matrix.mul_assoc, a,
      Matrix.smul_mul]
  · have z : (fun i => ((der ξ (fun i => (w i : ℝ)) i : ℝ) : ℂ)) = der (cx ξ) fun i => (w i : ℂ) :=
      der_map ofRealHom _ ξ
    rw [← e', der_ev m, ← hL, map_smul, hL, ← z, b]
    ext; simp [ev]

theorem loc_stab (hk : IsSymplecticMatrix k) (h : per (cx k) ∈ Loc w) {T} (hT : T ∈ stabG (bc ℂ (ln w)))
    (hU : InU (cx k * T)) : per (cx k * T) ∈ Loc w := by
  obtain ⟨B, hB, e⟩ := symplectic_frame_period_factorisation hk
  obtain ⟨A, hA, e'⟩ := hU.factor
  have l : bc ℂ (ln w) = Submodule.span ℂ {fun i => (w i : ℂ)} := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      exact Submodule.mem_span_singleton.2 ⟨c, by ext; simp⟩
    · rintro _ rfl
      exact ⟨_, Submodule.mem_span_singleton_self _, by ext; simp⟩
  rw [l] at hT
  obtain ⟨x, hx, q⟩ := exists_tensorEval_eq_of_mem_stabilizer hT (Submodule.mem_span_singleton_self _)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  refine gr_conj h hU.sieg hT.1 ((isUnit_nonsing_inv_iff.2 hB).mul hA) ?_ q
  rw [Matrix.mul_assoc, ← e', ← Matrix.mul_assoc _ (cx k), e, Matrix.mul_assoc B,
    nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 hB)]

theorem loc_act (hβ : IsSymplecticMatrix β) (h : Act β Ω u A) : Ω ∈ Loc w ↔ u ∈ Loc (ev w β) := by
  have s := hβ.map (Int.castRingHom ℂ)
  have e : NormalizedPeriodMatrix Ω * β.map (Int.castRingHom ℂ) = A * NormalizedPeriodMatrix u := h.2.2.2
  have m : (fun i => ((ev w β i : ℤ) : ℂ)) = ev (fun i => (w i : ℂ)) (β.map (Int.castRingHom ℂ)) :=
    ev_map (Int.castRingHom ℂ) w β
  refine ⟨fun a => gr_conj (c := 1) a h.2.1 s h.2.2.1 e (by rw [one_smul, m]), fun a =>
    gr_conj (c := 1) a h.1 s.inv (isUnit_nonsing_inv_iff.2 h.2.2.1) ?_
      (by rw [one_smul, m, tensorEval_tensorEval_inv s])⟩
  rw [← nonsing_inv_mul_cancel_left _ (NormalizedPeriodMatrix u) ((isUnit_iff_isUnit_det _).1 h.2.2.1), ← e,
    Matrix.mul_assoc, Matrix.mul_assoc, symplectic_matrix_mul_inv_cancel s, Matrix.mul_one]

open Polynomial in
theorem ev_one_add {R : Type} [Field R] [CharZero R] {n : ℕ} {N : Mat R n} (hN : N * N = 0)
    {v : Ten R J n} (hv : der N v = 0) : ev v (1 + N) = v := by
  funext K
  let T : Mat R[X] n := 1 + (X : R[X]) • N.map C
  have n2 : N.map C * N.map C = (0 : Mat R[X] n) := by rw [← Matrix.map_mul, hN]; simp
  have m : T * N.map C = N.map C := by simp [T, Matrix.add_mul, n2]
  have m' : N.map C * T = N.map C := by simp [T, Matrix.mul_add, n2]
  have z := congrFun (der_ev (m.trans m'.symm) fun i => C (v i)) K
  rw [← der_map, hv] at z
  have D : derivative (ev (fun i => C (v i)) T K) = 0 := by
    refine Eq.trans ?_ (z.trans (by simp [ev]))
    simp only [ev, der, derivative_sum, derivative_C_mul, derivative_prod_finset, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : derivative (T (i s) (K s)) = (T * N.map C) (i s) (K s) := by
      rw [m]; by_cases q : i s = K s <;> simp [T, one_apply, q]
    rw [this, mul_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), Function.update_self,
      Finset.prod_congr (f := fun t => T (i t) (Function.update K s a t)) (g := fun t => T (i t) (K t))
        rfl fun t ht => by rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]]
    ring
  have ev' : ∀ t : R, eval t (ev (fun i => C (v i)) T K) = ev v (1 + t • N) K := fun t => by
    refine (congrFun (ev_map (evalRingHom t) _ T) K).trans ?_
    congr 1
    · simp
    · ext i j; simp [T, one_apply, apply_ite (eval t), mul_comm t]
  have a := ev' 1
  have b := ev' 0
  rw [eq_C_of_derivative_eq_zero D, eval_C] at a b
  simpa [ev_one] using a.symm.trans b

theorem loc_shift (h : u ∈ Loc w) {S : Mat ℤ g} (hS : S.IsSymm) (hw : der (blk 0 0 S 0) w = 0)
    {τ : ℂ} (h' : Sieg (u + τ • S.map (↑))) : u + τ • S.map (↑) ∈ Loc w := by
  obtain ⟨L, hL⟩ := exists_derLin (S := ℂ) (J := J) (n := g + g)
  have b : τ • (blk 0 0 S 0).map (Int.castRingHom ℂ) = blk 0 0 (τ • S.map (↑)) 0 := by
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp [blk, -Fin.natAdd_eq_addNat]
  have o : ∀ Y : Mat ℂ g, 1 + blk 0 0 Y 0 = blk 1 0 Y 1 := fun Y => by
    rw [← submatrix_one_equiv finSumFinEquiv.symm, ← fromBlocks_one]
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp [blk, -Fin.natAdd_eq_addNat, -fromBlocks_one]
  have y : (S.map ((↑) : ℤ → ℂ))ᵀ = S.map (↑) := hS.map _
  refine gr_conj (c := 1) (T := blk 1 0 (τ • S.map (↑)) 1) h h' ?_ isUnit_one ?_ ?_
  · unfold IsSymplecticMatrix blk StandardAlternatingMatrix₂
    simp only [reindex_apply, transpose_submatrix, submatrix_mul_equiv]
    simp [fromBlocks_transpose, fromBlocks_multiply, y]
  · ext i j
    induction j using Fin.addCases <;>
      simp [mul_apply, Fin.sum_univ_add, blk, NormalizedPeriodMatrix, one_apply, Pi.single_apply, eq_comm (a := i),
        -Fin.natAdd_eq_addNat]
  · rw [one_smul, ← o]
    refine ev_one_add (by simp [blk, fromBlocks_multiply]) ?_
    rw [← b, ← hL, map_smul, LinearMap.smul_apply, hL]
    erw [← der_map (Int.castRingHom ℂ), hw]
    ext; simp

end MumfordTateTateForms.AH
